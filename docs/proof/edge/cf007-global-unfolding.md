# CF007: an exact geometric reduction

## Scope and status

This note proves a reduction of **every embedded convex-faced CF007
realization** to two independent convex caps. It also settles its flat-cap
cases. It does **not** prove that every nonflat realization unfolds.
The remaining global separation statement is identified below; the
72-tree covering assertion is still open.
Section 5 gives an exact counterexample to promoting the two residual
trees' local angle conditions to sufficient global nonoverlap conditions.

Use the vertices `X,P,Q,A,B,C` and the original faces

\[
XAB,\quad XBC,\quad XCA,\quad PQCA,\quad BPQ,\quad BPA,\quad BQC.
\tag{1}
\]

Here `PQCA` is a positive-area convex quadrilateral; collinear boundary
corners are permitted. In the census labeling,

\[
(X,P,Q,C,A,B)=(0,1,2,3,4,5).
\]

The three edges `AB,BC,CA` are original surface edges. Their vertices
cannot be collinear: otherwise the largest of those three segments would
contain the third vertex in its interior, contrary to embeddedness of
the original cell complex. Thus the filled virtual triangle
\(\Delta=\operatorname{conv}\{A,B,C\}\) is nondegenerate.

## 1. Reflection preserves the complete unfolding problem

**Lemma.** Suppose `B` is off the plane of `PQCA`, and `X` is off the
plane of `ABC`. There is an embedded star-shaped realization of (1) with
the same intact face polygons, in which the tetrahedral mantle at `X`
and the quadrilateral-pyramid cap lie on opposite sides of `ABC`.
Moreover, the two realizations have exactly the same successful retained
hinge patterns.

**Proof.** Let

\[
K=\operatorname{conv}\{P,Q,C,A,B\}.
\]

Since `PQCA` is convex and `B` is off its plane, `K` is a convex
quadrilateral pyramid. Its boundary is partitioned into the quadrilateral
and the four triangles `BPQ,BQC,BCA,BAP`. This statement remains true with
a flat quadrilateral corner: some neighboring triangular pieces may then
be coplanar, but still partition the convex boundary without overlap.

The plane of `ABC` intersects the plane of the quadrilateral in the line
`AC`. Convexity of `PQCA` puts `P,Q` on the same closed side of that line,
with at least one strictly on that side. Consequently `K` lies on one
closed side of the plane `ABC`.

If `X` is already on the opposite open side, leave it unchanged.
Otherwise reflect it across the plane `ABC`, obtaining `X'`. Reflection
fixes `A,B,C` pointwise. It therefore gives an isometry on each of
`XAB,XBC,XCA`, preserving all labeled boundary segments. The other four
faces are unchanged. These face isometries agree on all shared original
edges, including `AB,BC,CA`.

Let

\[
T=\operatorname{conv}\{X',A,B,C\}.
\]

The tetrahedron `T` lies in the opposite closed half-space from `K`, and
its section in their common plane is exactly `Delta`. Hence

\[
T\cap K=\Delta.
\]

For a strictly convex quadrilateral, `Delta` is a full triangular facet
of `K`. With a flat quadrilateral corner it can be a triangular part of
a larger coplanar facet. In either case it is a closed disk on the
boundary of the convex ball `K`. Gluing the two convex balls along that
disk gives an embedded ball whose boundary consists of exactly (1),
with `X'` replacing `X`.

Any point in the relative interior of `Delta` is interior to the union
and belongs to both convex solids. The segment from it to any point of
the union stays in whichever convex solid contains that point. Thus the
new realization is star-shaped about an interior point.

Finally, compose a planar layout of either realization with the inverse
face isometries. Original polygons remain intact, retained whole edges
still agree pointwise, and the planar face images are unchanged. This
transfers every successful layout in both directions, with precisely the
same retained hinges. QED.

**Consequence.** No separate global unfolding proof is needed for a
nested tetrahedral dent or a pyramid contained inside a tetrahedron.
Their face metrics are already covered by the opposite-cap case. This
reduction does not require classifying possible same-side containments.

It also shows that a nonflat CF007 counterexample, if one exists, can be
chosen star-shaped. Extrinsic nonintersection supplies no additional
restriction coupling the two opposite caps beyond their common triangle.

## 2. Flat caps are already settled

### Flat tetrahedral mantle

Suppose `X` lies in the plane `ABC`. The three original triangles are an
embedded planar disk with boundary `ABC`. By the planar Jordan theorem,
they tile exactly `Delta`; in particular `X` lies in its interior.

The entire surface is therefore the convex quadrilateral pyramid `K`,
with its triangular face `ABC` subdivided into `XAB,XBC,XCA`. Apply the
[unfolding theorem for five convex faces](five-face-convex-lower-bound.md)
to the unrefined pyramid, treating `ABC` as one intact face. Keep that
face's placement and subdivide it by its three original triangles.
Retain the subdivision edges `XA,XB,XC`. The planar images still have
disjoint interiors, and their retained hinge graph is connected.

The retained graph may contain cycles introduced by the flat subdivision.
If a dual tree is required, restrict it to a spanning tree without
moving any face. This removes only whole original hinges and preserves
the layout.

### Flat quadrilateral-pyramid cap

Suppose `B` lies in the plane of `PQCA`. Then all four faces
`PQCA,BPQ,BPA,BQC` are coplanar. They form an embedded planar disk with
boundary `ABC`, so they tile `Delta`. This whole patch is supported by
each of the lines `AB,BC,CA`.

The [two-supported-fans theorem](triangular-bipyramid-unfolding.md)
supplies a fan development of the mantle at `X`, supported by at least
one of these edges. Place the tiled triangle on the opposite side of
that supporting line, matching the shared edge. Internal nonoverlap of
each patch and the opposite half-planes prove global nonoverlap. Retain
their internal hinges and the joining edge; again a spanning-tree
restriction leaves all placements unchanged.

Thus the unresolved case has two nonflat caps.

## 3. A constrained three-tetrahedron formulation

For a strictly convex quadrilateral, its diagonal `AQ` divides it into
`ACQ` and `AQP`. Coning this partition to `B` divides `K` into two
nondegenerate tetrahedra with disjoint interiors:

\[
\operatorname{conv}\{A,B,C,Q\},\qquad
\operatorname{conv}\{A,B,Q,P\}.
\]

After the reflection in Section 1, the entire solid is the outward union
of these two tetrahedra and `XABC`. All three share the original edge
`AB`, and their outer vertices form the path

\[
X-C-Q-P.
\]

The refined eight triangular faces are

\[
ABX,\ XAC,\ XBC,\ ACQ,\ BCQ,\ AQP,\ BQP,\ ABP.
\]

This is the stacked six-vertex triangular incidence. However, a net of
that refinement solves the original CF007 problem only if **the new
diagonal `AQ` remains uncut**: its two coplanar triangles must form the
single original face `PQCA`. Unfoldability of the unconstrained
refinement alone is insufficient.

If a flat quadrilateral corner makes this diagonal produce a degenerate
triangle, its other diagonal `PC` gives two positive-area triangles.
The analogous retained-diagonal requirement applies. A positive-area
convex quadrilateral with four distinct vertices can have at most one
flat corner, so one of the two choices is nondegenerate.

## 4. What the reduction does not yet prove

The [exact support obstruction](small-global-obstacles.md) rules out
closing the opposite-cap case by merely intersecting the caps' supported
boundary-edge sets. The two most persistent candidate trees are

\[
H_L=\{XA,XC,PQ,PA,QB,BC\},\qquad
H_R=\{XA,XC,PQ,PB,QC,AB\}.
\]

Their necessary local inequalities are recorded in that note. The
missing statement is global: after selecting a locally permissible tree,
one must separate remote face pairs, whose copies of a common original
vertex need not coincide.

For example, in `H_L`, the lower triangle `XAB` and the upper triangle
`BQC` have different planar copies of `B`. Their disjointness does not
follow from the retained sector angle at `B`. The same issue occurs for
`XBC` and `BPA` in `H_R`, and for the quadrilateral against remote lower
triangles. Reflection makes the spatial model simpler but does not itself
supply these planar separating inequalities.

A sufficient universal proof would establish a covering family with
explicit global separation conditions, or prove the stacked-six-vertex
unfolding theorem with the required diagonal retained under the stated
coplanarity constraint. Neither assertion is established here.

## 5. Exact failure of the two residual trees despite their local tests

The missing global implication is substantive. The following embedded
CF007 realization satisfies all the local tests for **both** `H_L` and
`H_R`, but each tree has a remote interior overlap:

\[
\begin{aligned}
X&=(-4,2,-8),&P&=(-3,1,1),&Q&=(-3,2,1),\\
A&=(0,0,0),&B&=(1,0,0),&C&=(0,1,0).
\end{aligned}
\tag{2}
\]

Here `PQCA` is a convex parallelogram in `x+3z=0`. The tetrahedron and
pyramid are on opposite sides of `ABC`, so Section 1 proves embeddedness.
This is a counterexample to the sufficiency of the two candidate trees'
local conditions, not to unfoldability of the whole polyhedron.

### The local conditions hold strictly

Use the angle notation in
[the residual-tree calculation](small-global-obstacles.md#4-the-two-residual-trees-and-their-exact-local-conditions).
All of `a,b,u,v,w` are acute: their unnormalized incident-vector dot
products are respectively `5,7,4,19,6`. Both required three-angle sums
at `B` are therefore less than `3*pi/2`.

The two lower mantle totals `x_A,x_C` are greater than `pi`, by the
negative sum-of-cosines test. Direct cosine addition gives

\[
\cos x_A=-\frac{2(1+\sqrt{85})}{21},\qquad
\cos x_C=\frac{5-4\sqrt{685}}{81\sqrt2},
\]

while

\[
\cos s=-\frac3{\sqrt{11}},\qquad
\cos n=-\frac4{\sqrt{22}}.
\]

Since `pi<x_A,x_C<2*pi`, the desired comparisons
`s<2*pi-x_A` and `n<2*pi-x_C` reduce, respectively, to

\[
2\sqrt{11}(1+\sqrt{85})>63,
\qquad
4\sqrt{685}>5+\frac{324}{\sqrt{11}}.
\]

The first left side is greater than `66`, using `sqrt(11)>33/10` and
`sqrt(85)>9`. For the second, use `sqrt(685)>26` and

\[
104>5+\frac{1080}{11}>5+\frac{324}{\sqrt{11}}.
\]

Thus `x_A+s<2*pi` and `x_C+n<2*pi`. All four residual local tests hold.

### Exact coordinates of the offending triangles

Root either development at face `XAB`, and multiply every planar
coordinate by the positive factor `sqrt(21)`. Write lowercase letters
for developed vertices, and distinguish the two copies of `B` by
`b,b'`. Define the clockwise quarter-turn by

\[
R_{\rm cw}(x,y)=(y,-x).
\]

The common lower mantle, whose retained hinges are `XA,XC`, then has

\[
\begin{aligned}
x&=(0,0),&a&=(42,0),&b'&=(44,\sqrt{17}),\\
c&=(41,-2\sqrt5),\\
b&=\left(\frac{3526-2\sqrt{685}}{81},
          -\frac{172\sqrt5+41\sqrt{137}}{81}\right).
\end{aligned}
\tag{3}
\]

These coordinates follow successively from triangle side lengths and
placing adjacent triangles on opposite sides of their hinge. For
example,

\[
b=\frac{86}{81}c+\frac{\sqrt{137}}{81}R_{\rm cw}(c).
\]

In `H_L`, the triangle `BQC` is attached across `BC`. Its new vertex is

\[
q_L=b+3(c-b)+\frac{\sqrt6}{2}R_{\rm cw}(c-b).
\tag{4}
\]

In `H_R`, the triangle `BPA` is attached across `AB`. Its new vertex is

\[
p_R=a-3(b'-a)+\sqrt2R_{\rm cw}(b'-a)
=(36+\sqrt{34},-3\sqrt{17}-2\sqrt2).
\tag{5}
\]

For an interior-disjoint candidate development, the opposite-side
choice at each retained hinge is forced. Hence these coordinates,
up to an overall rigid motion or reflection, apply to every possible
nonoverlapping realization of the specified trees.

### Rational witnesses of positive interior overlap

The rational point

\[
z_L=(216/5,3)
\]

lies strictly inside both counterclockwise triangles `(x,a,b')` and
`(c,b,q_L)`. Thus `XAB` and `BQC` overlap in `H_L`.

Likewise

\[
z_R=(211/5,-19/2)
\]

lies strictly inside both counterclockwise triangles `(b',a,p_R)` and
`(x,b,c)`. Thus `BPA` and `XBC` overlap in `H_R`.

Here is a rational certificate for both assertions. Each square-root
interval is strict and is checked by squaring its two positive rational
endpoints:

| Radical | Lower endpoint | Upper endpoint |
|---|---:|---:|
| `sqrt(2)` | 1.414 | 1.415 |
| `sqrt(5)` | 2.236 | 2.237 |
| `sqrt(6)` | 2.449 | 2.450 |
| `sqrt(17)` | 4.123 | 4.124 |
| `sqrt(34)` | 5.830 | 5.831 |
| `sqrt(137)` | 11.704 | 11.705 |
| `sqrt(685)` | 26.172 | 26.173 |

For a listed triangle `(v_0,v_1,v_2)`, let

\[
D_i=\det(v_{i+1}-v_i,z-v_i),\qquad i\pmod3.
\]

Substituting the intervals into (3)–(5), using interval addition and the
minimum and maximum of the four endpoint products for multiplication,
gives these **rational lower bounds**:

| Point | Counterclockwise triangle | Lower bound for `D_0` | Lower bound for `D_1` | Lower bound for `D_2` |
|---|---|---:|---:|---:|
| `z_L` | `(x,a,b')` | 126 | 1.05 | 46.11 |
| `z_L` | `(c,b,q_L)` | 27.71 | 19.86 | 3.63 |
| `z_R` | `(b',a,p_R)` | 19.82 | 4.64 | 5.20 |
| `z_R` | `(x,b,c)` | 42.96 | 2.02 | 200.69 |

Every entry is positive. Thus each point is strictly inside both of its
listed triangles, and a neighborhood of that point lies in both face
interiors. This is an exact positive-area overlap certificate, using no
floating-point angle or intersection test.

Consequently, any universal CF007 argument must either choose other
hinge trees for some locally permissible cases or supply stronger
hypotheses before selecting `H_L` or `H_R`.
