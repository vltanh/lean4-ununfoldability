# CF007: a complete coordinate domain, including the weak boundary

This is a pen-and-paper reduction of the entire CF007 unfolding problem.
It is not a universal unfolding proof. Together with the already settled
flat-cap cases, it replaces the remaining spatial embedding conditions by
ten scalar parameters and three elementary inequalities. It also proves
that a universal strict-quadrilateral theorem would cover the weakly
convex boundary, without an additional family of unfolding arguments.

Use the original faces

\[
XAB,\quad XBC,\quad XCA,\quad APQC,\quad BAP,\quad BPQ,\quad BQC.
\tag{1}
\]

In the census labels, `(X,P,Q,C,A,B)=(0,1,2,3,4,5)`.
The quadrilateral remains one intact original face.

## 1. The complete nonflat domain

Choose real parameters

\[
c,x,y,r,s,t\in\mathbb R,\qquad d,h,h_X>0,\qquad k\ge0.
\]

There are ten parameters in total. Put

\[
\begin{aligned}
A&=(0,0,0),&B&=(1,0,0),&C&=(c,d,0),\\
X&=(x,y,-h_X),&W&=(rd,-rc,h),\\
P&=sC+W,&Q&=tC+kW,
\end{aligned}                                                    \tag{2}
\]

and write

\[
\delta=t-ks.
\]

Require

\[
\boxed{k\ge0,\qquad\delta\ge0,\qquad\delta+k-1\ge0,}             \tag{3}
\]

and exclude the two coincidences `Q=C` and `Q=P`, equivalently
`(k,t)=(0,1)` and `(k,t)=(1,s)`.

**Theorem 1.** Every choice (2)--(3) gives an embedded, convex-faced
CF007 sphere with both caps nonflat. Its quadrilateral is strictly convex
if and only if all three inequalities in (3) are strict. Conversely,
every eligible CF007 surface with both caps nonflat is facewise isometric
to one of these surfaces, after a possible incidence relabeling and a
common similarity. Consequently it has exactly the same successful
original-edge hinge patterns as that representative, up to relabeling.

### Proof of the forward direction

The vectors `C,W` are linearly independent: `d,h>0`. In their plane use
the affine coordinates given by this ordered basis. The quadrilateral
boundary `A,C,Q,P` then has coordinates

\[
(0,0),\quad(1,0),\quad(t,k),\quad(s,1).
\]

For each directed edge, the two other vertex determinants are as follows:

| Edge | Determinants against the other two vertices |
| --- | --- |
| `A -> C` | `k, 1` |
| `C -> Q` | `k, delta+k-1` |
| `Q -> P` | `delta, delta+k-1` |
| `P -> A` | `1, delta` |

Thus (3) places every other vertex in the inner closed half-plane of
each edge. The vertices are distinct by the stated exclusions; `P` is
off `AC`, and `A,C` are distinct. These edge inequalities describe a
positive-area convex quadrilateral with the given cyclic order. Strict
convexity is precisely strict positivity of `k,delta,delta+k-1`.
This uses affine coordinates only to check convexity; no unfolding
metric is changed by an affine map.

The point `B` is off the quadrilateral plane. Indeed any vector in
`span(C,W)` with zero third coordinate is a multiple of `C`, whereas
`B=(1,0,0)` is not a multiple of `C` because `d>0`. Therefore

\[
K=\operatorname{conv}\{A,P,Q,C,B\}
\]

is a convex quadrilateral pyramid, allowing a marked flat base corner.
All its labeled triangular sides have positive area. All its vertices
have nonnegative third coordinate. When `k>0`, its section at height
zero is exactly `ABC`, which is a triangular facet. When `k=0`, (3) and
distinctness give `t>1`, so `Q=tC` lies beyond `C` on the ray `AC`.
The zero-height facet is then `ABQ`, partitioned by `BC` into `ABC`
and the original triangle `BCQ`. In either case the triangle `ABC`
is a disk in the boundary of `K`.

The tetrahedron

\[
T=\operatorname{conv}\{X,A,B,C\}
\]

is nondegenerate and lies at nonpositive height, meeting the height-zero
plane exactly in `ABC`. Hence `K intersect T = ABC`. Gluing the two
convex balls along this boundary disk gives an embedded ball. Its
boundary consists precisely of the seven faces (1), with their proper
original cell intersections. This also verifies the `k=0` case: `BCQ`
is the part of the larger flat facet left outside the gluing disk.

### Proof of completeness

The [opposite-cap reflection lemma](cf007-global-unfolding.md#1-reflection-preserves-the-complete-unfolding-problem)
replaces any nonflat CF007 surface by a facewise isometric representative
whose tetrahedral mantle and quadrilateral-pyramid cap lie on opposite
sides of `ABC`. This replacement preserves every successful hinge
pattern in both directions. The triangle `ABC` is nondegenerate by
embeddedness of its three original edges.

Normalize by a Euclidean similarity so that `A=0`, `B=(1,0,0)`,
`C=(c,d,0)` with `d>0`. Choose the normal orientation so that the
quadrilateral-pyramid cap is at nonnegative height and `X` has negative
height. At least one of `P,Q` is off `AC`, since the quadrilateral has
positive area. If necessary use the incidence symmetry

\[
(A,C,P,Q)\longmapsto(C,A,Q,P)
\]

and normalize again, so that `P` is off `AC`. Nonflatness of the pyramid
then gives a positive height `h` for `P`. Decompose its horizontal
projection into the independent directions `(c,d,0)` and `(d,-c,0)`.
This gives unique `s,r` with `P=sC+W` as in (2).

Since `Q` lies in the same quadrilateral plane, it has a unique expression
`Q=tC+kW`. Convexity puts it on the same closed side of `AC` as `P`, so
`k>=0`. The edge determinant table gives the remaining two inequalities
in (3). Distinct original vertices exclude exactly the stated
coincidences. Finally write `X=(x,y,-h_X)` with `h_X>0`. This proves
completeness. QED.

## 2. The strict case is a product domain

For strict quadrilaterals one may replace `t` by

\[
t=ks+\max(0,1-k)+g,\qquad k,g>0.                    \tag{4}
\]

Now the independent parameters are

\[
c,x,y,r,s\in\mathbb R,\qquad d,h,h_X,k,g>0.
\]

Every point of this product domain is an eligible strict realization,
and every nonflat strict CF007 metric has such a representative. There
are no additional spatial intersection tests. If polynomial charts are
desired, split into `k>=1` and `0<k<=1`; (4) is polynomial in each chart.

This does not reduce the continuum of metrics to finitely many samples.
It identifies an exhaustive geometric domain on which a proposed
unfolding theorem must hold. In particular, imposing `r>=0` or bounds
on `s,t` would restrict this domain and cannot be done without proof.

## 3. The entire weak boundary follows conditionally from the strict case

**Theorem 2.** If every strict-quadrilateral realization in (4) unfolds,
then every eligible CF007 realization unfolds.

**Proof.** The [flat-cap cases](cf007-global-unfolding.md#2-flat-caps-are-already-settled)
already unfold. For the remaining nonflat case use Theorem 1, including
its weak boundary. Keep `A,B,C,X,P` fixed. For `epsilon>0` set

\[
k_\epsilon=k+\epsilon,\qquad
\delta_\epsilon=\delta+\epsilon,\qquad
t_\epsilon=k_\epsilon s+\delta_\epsilon,
\]

\[
Q_\epsilon=t_\epsilon C+k_\epsilon W
            =Q+\epsilon(P+C).                              \tag{5}
\]

The three determinants governing strict convexity become

\[
k+\epsilon>0,\quad\delta+\epsilon>0,\quad
\delta+k-1+2\epsilon>0.
\]

Every perturbed surface is therefore eligible and strictly convex-faced
by Theorem 1, and it converges to the original surface. All original
edge lengths and face areas have positive limits.

By the assumed strict theorem, choose an unfolding for each member of
a sequence `epsilon -> 0`. There are only 209 original dual spanning
trees. Passing to a subsequence fixes one tree. Normalize one original
triangular root face, and develop the other faces coherently along
that tree. These developments depend continuously on the vertex
coordinates when the faces have positive area and the hinges positive
length, including marked flat polygon corners.
For the quadrilateral, choose any three labeled vertices that are
noncollinear in the limiting face. The same triple remains noncollinear
nearby and determines continuous rigid face coordinates; a flat fourth
corner therefore causes no discontinuity.

An intersection of two limiting face interiors would contain a point
strictly on the inner side of every edge of both polygons. All these
finitely many strict inequalities persist in nearby developments,
contradicting their nonoverlap. The limiting tree layout therefore has
disjoint face interiors. Its retained hinges still match and connect
all seven original faces, and no original face is cut. It is the
required edge unfolding. QED.

The theorem is conditional: a universal strict CF007 unfolding proof is
still missing. It identifies the exact remaining domain and proves that
neither weak quadrilateral corners nor spatial self-intersection checks
require an independent closure after that domain is solved.

## Current status

The [supported-petal theorem](cf007-supported-petal-region.md) proves one
full-dimensional nonconvex region, but its hypotheses are not automatic
in (4). No complete incidence label is closed here. The global vertex
bound remains `6 <= V_min <= 7`.
