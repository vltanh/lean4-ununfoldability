# A positive CF007 region: a supported pyramid cap and one prescribed net

## Status

This is a complete pen-and-paper theorem for a full-dimensional region of
CF007. It does not close CF007 or the six-vertex minimum. No Lean or solver
argument is used. The proof uses the established convex-dome petal-unfolding
theorem, already imported in `five-face-convex-lower-bound.md`.

Use the original faces

\[
XAB,\quad XBC,\quad XCA,\quad APQC,\quad BAP,\quad BPQ,\quad BQC.
\]

This is CF007 with `(X,P,Q,C,A,B)=(0,1,2,3,4,5)`. The quadrilateral
is kept intact throughout. Assume these faces give an eligible embedded
convex-faced sphere, with distinct vertices and positive-area faces.

## 1. Supported cap theorem

Choose orthonormal coordinates in the quadrilateral plane and write

\[
A=(0,0,0),\quad C=(0,L,0),\quad
P=(p,a,0),\quad Q=(q,b,0),\quad B=(r,s,h),
\]

where `L,p,q>0`, `h != 0`, and the quadrilateral `APQC` is convex
and positively oriented. Suppose

\[
0\le a\le b\le L,\qquad r\ge0. \tag{1}
\]

Then the four-face pyramid cap `APQC,BAP,BPQ,BQC` has a
nonoverlapping development supported by the line `AC`. The retained
internal hinges are precisely `AP,PQ,QC`: keep the quadrilateral fixed
and unfold its three triangular petals outward.

**Proof.** Let `b0=(r,s)` be the orthogonal projection of `B` to the
quadrilateral plane. For a directed boundary edge `e=u->v` of the
positively oriented quadrilateral, let

\[
n_e=\frac{(v_y-u_y,-(v_x-u_x))}{|v-u|}
\]

be its outward unit normal in the plane. Put

\[
d_e=-n_e\cdot(b_0-u).
\]

Thus `d_e` is the signed inward distance of `b0` from the edge's
line; it may be negative. Its orthogonal foot on that line is
`b0+d_e*n_e`. The distance from the spatial apex `B` to the line is
`sqrt(d_e^2+h^2)`. Consequently the unfolded apex copy on the outward
side of `e` is exactly

\[
b_e=b_0+\left(d_e+\sqrt{d_e^2+h^2}\right)n_e. \tag{2}
\]

This formula uses the positive distance and gives the unique
opposite-side rigid placement of the triangle. Since `h != 0`, its
coefficient of `n_e` is strictly positive, even when `d_e<0`.

For the three retained hinges their normal first coordinates are

\[
(n_{AP})_x=\frac{a}{\sqrt{p^2+a^2}},\quad
(n_{PQ})_x=\frac{b-a}{\sqrt{(q-p)^2+(b-a)^2}},\quad
(n_{QC})_x=\frac{L-b}{\sqrt{q^2+(L-b)^2}}.
\]

They are all nonnegative by (1). Formula (2) therefore gives
`(b_e)_x >= r >= 0` for every petal. The quadrilateral and the petal
hinge endpoints also have nonnegative first coordinate. Convexity of
each face puts every developed face in the closed half-plane `x>=0`,
whose boundary is `AC`.

The solid `conv{A,P,Q,C,B}` is a convex quadrilateral pyramid,
regardless of where `b0` lies. Its full petal unfolding about `APQC`
is nonoverlapping by the convex-dome theorem. Deleting the fourth
petal `ABC` preserves nonoverlap. The three retained hinges connect
all four remaining original faces. This proves the assertion. QED.

If the quadrilateral has a flat corner, merge the adjacent coplanar side
triangles before applying the dome theorem, then restore their original
subdivision. Their collinear base hinges induce the same rigid placement
in (2), so the argument also applies to the original weakly convex faces.

For a strictly convex quadrilateral, the two nonobtuse corner conditions
at `A` and `C` are exactly `a>=0` and `b<=L`; convexity then forces
`a<b`. Thus the coordinate hypothesis has a simple geometric meaning:
the base quadrilateral lies between the lines through `A,C`
perpendicular to `AC`, and the projection of the pyramid apex lies
on its side of `AC`. The proof also covers all weak equalities in (1),
provided the stated original faces and edges remain nondegenerate.

## 2. Gluing the lower mantle

Write its two boundary corner sums as

\[
x_A=\angle XAB+\angle XAC,\qquad
x_C=\angle XCA+\angle XCB.
\]

**Theorem.** In addition to (1), suppose

\[
x_A\le\pi,\qquad x_C\le\pi. \tag{3}
\]

Then the entire CF007 surface has a nonoverlapping edge unfolding
with retained original hinges

\[
\boxed{\{XA,XC,AP,PQ,QC,AC\}}. \tag{4}
\]

**Proof.** Cut `XB` within the mantle and retain `XA,XC`. Its three
triangles develop in consecutive sectors about `X`. For three spatial
rays, the sum of the three pairwise angles is at most `2*pi`, by the
spherical triangle inequality applied through an antipodal ray. Thus
the three triangle interiors do not overlap.

Root this fan at `XAC`, putting the root on one side of `AC`. The
other two copies of `B` have signed perpendicular distances from `AC`
proportional, with positive length factors, to `sin(x_A)` and
`sin(x_C)`. Conditions (3), with positive individual corner angles,
make both nonnegative. Every developed mantle face therefore lies in
the same closed half-plane. This is the first support test in
`triangular-bipyramid-unfolding.md`, relabeled to the edge `AC`.

Place this supported mantle on the opposite side of `AC` from the
supported four-face cap of Section 1. Both patches are internally
nonoverlapping, and their face interiors lie in opposite open
half-planes. Their common edge `AC` is matched pointwise and retained.
The two-hinge mantle path and the three-hinge cap star are joined by
this one edge, giving a tree on all seven original faces. Its six
hinges are exactly (4). QED.

In census labels the retained edge set is

\[
\{03,04,12,14,23,34\}.
\]

The angle hypotheses have an exact vector form with no angle
computations. For nondegenerate incident triangles, (3) is equivalent to

\[
(X-A)\cdot\left(\frac{B-A}{|B-A|}+\frac{C-A}{|C-A|}\right)\ge0,
\]

\[
(X-C)\cdot\left(\frac{A-C}{|A-C|}+\frac{B-C}{|B-C|}\right)\ge0. \tag{5}
\]

Indeed the left sides, after division by the positive spoke lengths,
are the sums of the respective corner cosines. For two angles in
`(0,pi)`, this sum has the sign of the cosine of half their sum, by the
cosine-addition identity. For fixed `A,B,C`, the allowed `X` values
therefore form the intersection of two explicit closed half-spaces.

## 3. A strict nonconvex fixture and openness

Take

\[
\begin{aligned}
 A&=(0,0,0),& C&=(0,1,0),\\
 P&=(1,1/4,0),& Q&=(1,3/4,0),\\
 B&=(1/2,1/2,1),& X&=(3,0,10).
\end{aligned} \tag{6}
\]

The quadrilateral is strictly convex. All its turns are positive
(the consecutive unnormalized cross products are `1/2,1/2,1,1`).
Conditions (1) are strict: `0<1/4<3/4<1` and `r=1/2>0`.

Let `N=sqrt(3/2)=|AB|=|CB|`. The two left sides of (5) are

\[
\frac{23}{2N}>0,\qquad 1+\frac{12}{N}>0.
\]

Thus both mantle angle inequalities are strict as well.

For embeddedness, use the plane of `ABC`, whose equation is
`-x+z/2=0`. The convex pyramid `K=conv{A,P,Q,C,B}` lies on its
nonpositive side, and `ABC` is a triangular facet. The point `X`
has value `2>0`. Hence the tetrahedron `T=conv{X,A,B,C}` is on the
opposite side and meets `K` exactly in the triangle `ABC`. The union
is an embedded ball with precisely the seven original boundary faces.
All faces are positive-area and strictly convex.

This solid is nonconvex. Its original face `BPQ` lies in the plane
`x+z/2=1`. All of `K` lies in `x+z/2<=1`, while the boundary vertex
`X` has `x+z/2=8`. If the union were convex, the plane of the
relative interior of its boundary face `BPQ` would support the whole
solid, contradicting that strict inequality.

All properties used above are strict at (6): quadrilateral turns,
apex heights, separation of the two caps, both inequalities (5),
conditions (1), and failure of convexity. They persist under sufficiently
small perturbations within the CF007 realization space. For example,
use the independent coordinates `(L,p,a,q,b,r,s,h,X_x,X_y,X_z)`,
then fix one positive scale. This yields a nonempty open set of
nonconvex CF007 realizations, rather than only a symmetric or planar
special case.

## 4. Exact extension of the cap criterion

The geometric restrictions (1) are sufficient, but the proof actually
needs only the three explicit inequalities

\[
r+(n_e)_x\left(d_e+\sqrt{d_e^2+h^2}\right)\ge0,
\qquad e\in\{AP,PQ,QC\}. \tag{7}
\]

For the fixed three-petal cap net these are necessary and sufficient
for support by `AC`: all other polygon vertices already lie in
`x>=0`. Therefore the same prescribed net (4) works whenever (3) and
(7) hold, even if the projection condition or the nonobtuse base-corner
conditions in (1) fail. This is a direct geometric certificate for
that one net, not a universal covering assertion.

## Source for the imported dome theorem

J. O'Rourke, *Unfolding Polyhedra*, author-hosted survey, pp. 4–5,
https://www.science.smith.edu/~jorourke/Papers/PolyUnf0.pdf .
See also the full statement and its use in the repository's
`five-face-convex-lower-bound.md`, Sections 4–5.

No assertion that all CF007 pyramid caps support `AC`, or that the cap
always supports some boundary edge, is made here. Those stronger
statements are not proved by this argument. No full incidence family
is closed.
