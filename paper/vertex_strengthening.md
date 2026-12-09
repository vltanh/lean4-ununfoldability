---
title: "Seven faces are necessary and sufficient for vertex-ununfoldability"
author: "Research draft"
date: "9 December 2026"
fontsize: 11pt
documentclass: article
geometry:
  - margin=0.9in
colorlinks: true
linkcolor: blue
urlcolor: blue
header-includes:
  - \usepackage{amsmath,amssymb,mathtools,microtype,xurl}
  - \setlength{\emergencystretch}{3em}
abstract: |
  The minimum number of faces of a vertex-ununfoldable embedded, topologically convex polyhedron, preserving its original faces, is exactly seven. We give an explicit star-shaped example with ten vertices, fifteen edges, and seven faces; all coordinates are integers of absolute value at most eleven. A complete geometric proof excludes every relative rotation and both orientation choices at every possible connection between two groups of faces. The matching lower bound, with a complete classification and finite certificates, is proved in the companion lower-bound paper. The example belongs to a continuous family with infinitely many integer-coordinate realizations. Separately, for every positive integer k we construct an embedded, topologically convex polyhedron with 12k vertices, 18k edges, and 6k+2 maximal planar faces for which exactly k+1 connected unfolding components are necessary and sufficient. All arguments are pen-and-paper proofs. No Lean formalization is claimed.
---

# Results and conventions

A **vertex unfolding** retains selected original vertex or edge connections
between intact polygonal faces and places those faces isometrically in a
plane with disjoint interiors. Connections at copies of an original vertex
must be noncrossing in its cyclic neighborhood. Cuts through face interiors
are not allowed. Accidental contacts between unrelated points do not replace
original hinges. We use the convention of Abel, Demaine, and Demaine [1].

A polyhedron is **topologically convex** when its vertex-edge-face incidence
structure has a convex realization. Its geometry and its faces may still be
nonconvex. Every surface in this paper is an embedded polyhedral sphere,
and every face is a simple polygonal disk.

**Theorem 1 (sharp face minimum).** Among embedded, topologically convex
polyhedra with their original faces kept intact,

\[
\boxed{F_{\min}=7.}
\]

Every such polyhedron with at most six faces has a vertex unfolding.
There is an embedded, star-shaped example with integer coordinates and

\[
V=10,\qquad E=15,\qquad F=7,
\]

which has no nonoverlapping vertex unfolding preserving its original faces.
Its incidence structure is that of a cube with one vertex truncated.

The matching lower bound is proved in the companion paper [4], which
contains the complete seven-type classification of six-face incidence
structures and every finite unfolding certificate. The present paper
gives the explicit seven-face construction and its full geometric proof.

The remaining minimum-vertex and minimum-edge questions satisfy

\[
\boxed{7\le V_{\min}\le10,\qquad12\le E_{\min}\le15.}
\]

The example has three concave quadrilaterals, three concave pentagons, and
one triangle. The proof below treats all continuous hinge rotations and
both orientation choices. A continuous family is also proved.

This improves the twenty-vertex, twelve-face construction of [1], whose
minimality was asked in Section 5 of [2], and the twelve-vertex, eight-face
construction in the companion note [3]. It settles the face-count part
of that minimum-size question in the topologically convex class.
The question for convex-faced polyhedra is not addressed by these
concave-faced examples.

For a more global measure, let \(\nu(S)\) be the minimum number of connected
components of the retained original hinge structure in a nonoverlapping
planar placement of all intact faces of \(S\).

**Theorem 2.** For every integer \(k\ge1\), there is an embedded,
topologically convex polyhedron \(S_k\), with integer coordinates after one
uniform scaling, such that

\[
\boxed{
V(S_k)=12k,\quad E(S_k)=18k,\quad F(S_k)=6k+2,\quad
\nu(S_k)=k+1.
}
\]

Every vertex has degree three, and faces are maximal connected planar
pieces. In particular no fixed number of unfolding components suffices in
this class. The exact identity is
\(\nu(S_k)=(F(S_k)+4)/6\).

# The seven-face construction

## Coordinates and original faces

Let \(e_1,e_2,e_3\) be the coordinate unit vectors, and put

\[
P=(10,10,10),\qquad
X_i=5e_i-5(1,1,1),\qquad
Y_i=-2e_i,\qquad Z_i=-11e_i.
\]

Thus the three \(X_i\) are the permutations of \((0,-5,-5)\).
For each cyclic permutation \((i,j,k)\) of \((1,2,3)\), the seven faces are

\[
\begin{aligned}
Q_i&=(P,X_j,Y_i,X_k),\\
R_i&=(Z_j,Z_k,Y_k,X_i,Y_j),\\
B&=(Z_1,Z_2,Z_3).
\end{aligned}
\]

The three quadrilaterals \(Q_i\) are reflex at \(Y_i\); the three pentagons
\(R_i\) are reflex at \(X_i\). All seven are intact original faces. Their
supporting planes are

\[
\begin{aligned}
Q_i:&\quad 5x_i-3x_j-3x_k=-10,\\
R_i:&\quad x_i=0,\\
B:&\quad x_1+x_2+x_3=-11.
\end{aligned}
\]

![The compact ten-vertex, seven-face polyhedron. The base labels \(C_0,C_1,C_2\) in the diagram correspond to \(Z_1,Z_2,Z_3\) in the proof. The light quadrilaterals and dark pentagons cannot be joined at any original mixed vertex without overlap.](../diagrams/vertex_smaller_counterexample.pdf){width=98%}

## Geometric validity: a union of two tetrahedra

Write \(s=x_1+x_2+x_3\), and define

\[
\begin{aligned}
U&=\{s\ge-11,\quad 5x_i-3x_j-3x_k\ge-10
                 \text{ for }\{i,j,k\}=\{1,2,3\}\},\\
V&=\{s\ge-11,\quad x_i\le0\text{ for }i=1,2,3\}.
\end{aligned}
\]

The second is the coordinate tetrahedron
\(V=\operatorname{conv}\{(0,0,0),Z_1,Z_2,Z_3\}\).
For the first, let \(D_i\) have coordinate \(-1/4\) in position \(i\)
and \(-43/8\) in the other two positions. Then

\[
U=\operatorname{conv}\{P,D_1,D_2,D_3\}.
\]

Indeed, its three sloping inequalities are \(8x_i-3s\ge-10\), whose common
equality point is \(P\). On \(s=-11\), they become \(x_i\ge-43/8\),
giving exactly the base vertices \(D_i\). That base triangle lies strictly
inside the relative interior of \(B\), since all coordinates of every
\(D_i\) are negative. The union therefore has the single bottom face \(B\).

Consider the \(U\)-face in \(5x_1-3x_2-3x_3=-10\). On it,
\(x_2,x_3\le0\) implies \(x_1<0\), so membership in \(V\) is equivalent
to \(x_2,x_3\le0\). These two coordinate planes meet the triangular
face at \(X_2,X_3\), and meet each other there at \(Y_1\). Removing the
covered negative-quadrant portion leaves exactly the simple quadrilateral
\(Q_1=(P,X_2,Y_1,X_3)\).

On the \(V\)-face \(x_1=0\), membership in \(U\) is equivalent to

\[
5x_2-3x_3\ge-10,\qquad 5x_3-3x_2\ge-10;
\]

the third inequality is automatic. The two boundary lines meet at
\(X_1=(0,-5,-5)\) and meet the coordinate axes at \(Y_2,Y_3\).
The covered portion is the quadrilateral
\((0,0,0),Y_2,X_1,Y_3\). Its removal leaves precisely
\(R_1=(Z_2,Z_3,Y_3,X_1,Y_2)\). Coordinate permutations give the other
faces. Thus the listed seven polygons are exactly \(\partial(U\cup V)\),
and none has a hole.

The point \((-1,-1,-1)\) lies strictly inside both tetrahedra. Their
positive continuous radial exit functions, based at that point, have a
positive continuous maximum. Radial projection therefore identifies
\(\partial(U\cup V)\) with a sphere. The boundary is embedded and the
solid is star-shaped.

For distinct \(i,j,k\), the nonempty pairwise face intersections are

\[
\begin{aligned}
Q_i\cap Q_j&=PX_k,\\
R_i\cap R_j&=Z_kY_k,\\
Q_i\cap R_j&=Y_iX_j\quad (i\ne j),\\
R_i\cap B&=Z_jZ_k.
\end{aligned}
\]

The pairs \(Q_i,R_i\) and \(Q_i,B\) are disjoint. The exposed-face
calculation verifies these intersections directly and excludes additional
contacts. There are \(3+3+6+3=15\) edges and ten vertices, all of degree
three. The incidences are those of a cube with one vertex truncated:
the three quadrilaterals meet at the opposite, untruncated vertex; the
three pentagons border the added triangle. Truncating a vertex of a convex
cube realizes these incidences convexly, proving topological convexity.

## The color cut

Color the three quadrilaterals \(Q_i\) light and the other four faces dark.
At \(P\) all incident faces are light; at \(Z_i\) all are dark.
The only mixed vertices have incident triples

\[
X_i:\quad R_i,Q_j,Q_k,\qquad
Y_i:\quad Q_i,R_j,R_k.
\]

Coordinate permutations act transitively on each kind and interchange the
two same-colored incident faces. It suffices to exclude one cross-color
pair at \(X_1\) and one at \(Y_1\), even under arbitrary relative planar
isometries. Any connected unfolding must retain a connection between the
two nonempty color groups.

## At \(X_1\): a strict angle sum

Write \(X=X_1=(0,-5,-5)\). The pentagon \(R_1\) is reflex at \(X\).
The two sides of its missing wedge have vectors

\[
Y_2-X=(0,3,5),\qquad Y_3-X=(0,5,3).
\]

Their bisector is proportional to \((0,4,4)\), and their half-difference
to \((0,-1,1)\). If the missing angle is \(2\eta\), then

\[
\tan\eta=\frac14,\qquad
\cos(2\eta)=\frac{15}{17}.
\]

The adjacent quadrilateral \(Q_2\) has angle \(\beta\) between

\[
P-X=5(2,3,3),\qquad Y_2-X=(0,3,5).
\]

Consequently

\[
\cos\beta
=\frac{24}{\sqrt{22\cdot34}}
=\frac{12}{\sqrt{187}}.
\]

Both \(2\eta\) and \(\beta\) are acute, and

\[
\cos^2(2\eta)-\cos^2\beta
=\frac{27}{3179}>0.
\]

Thus \(\beta>2\eta\). At a proposed planar hinge, the two interior angles
sum to

\[
(2\pi-2\eta)+\beta>2\pi.
\]

Their interiors necessarily overlap locally. This excludes every
placement at \(X_1\), including reflected placements.

## At \(Y_1\): a fixed concave kite

Set \(Y=Y_1=(-2,0,0)\). The fixed white face is

\[
Q_1=(P,X_2,Y_1,X_3).
\]

Use the orthonormal vectors in its plane

\[
\mathbf u=(0,-1,1)/\sqrt2,\qquad
\mathbf v=(6,5,5)/\sqrt{86},
\]

with origin at \(Y\). Multiply these isometric coordinates, and the
moving face's isometric coordinates below, by the common factor \(\sqrt2\).
A common uniform scaling preserves every relative isometry and overlap
question. The fixed polygon is then the concave kite

\[
H=[(0,H_0),(-b,-d),(0,0),(b,-d)],
\]

where

\[
H_0=4\sqrt{43},\qquad
b=5,\qquad
d=\sqrt{43}.
\]

This kite is invariant under reflection \(u\mapsto-u\). Put

\[
\alpha=\arctan(b/d)=\arctan\frac5{\sqrt{43}},
\qquad
w=\frac{bH_0}{H_0+d}=4.
\]

Its missing local wedge at the origin has angular interval

\[
[-\pi/2-\alpha,\ -\pi/2+\alpha].
\]

The two open horizontal intervals

\[
\{(u,0):-w<u<0\},\qquad
\{(u,0):0<u<w\}
\tag{1}
\]

lie strictly inside \(H\). Its outer sides meet the line \(v=0\) at
\((\pm w,0)\); the notch sides meet that line only at the hinge.

The moving dark face is

\[
R_2=(Z_3,Z_1,Y_1,X_2,Y_3),
\]

in the plane \(y=0\). Its orthonormal coordinate vectors are

\[
\mathbf s=(-1,0,1)/\sqrt2,\qquad
\mathbf t=(1,0,1)/\sqrt2,
\]

again with origin at \(Y\). After the same common \(\sqrt2\) scaling,

\[
W:=Y_3=(-w,0),\qquad
X_2=(-w/2,-2w).
\tag{2}
\]

The segment \(WX_2\) is an actual boundary edge of the pentagon.
The incident rays \(YX_2\) and \(YZ_1\) have directions

\[
-\pi/2-\eta,\qquad -\pi/2+\zeta,
\qquad
\eta=\arctan(1/4),\quad \zeta=\pi/4.
\]

The interior sector of the pentagon is the convex interval between them.

## Every locally permissible rotation forces an edge crossing

The relevant angle inequalities are

\[
\zeta>\alpha,\qquad \alpha<3\eta.
\tag{3}
\]

The first follows from \(5/\sqrt{43}<1\).
For the second, \(\eta<\pi/6\), and the triple-angle formula gives

\[
\tan(3\eta)=\frac{47}{52}.
\]

The exact inequalities

\[
\frac5{\sqrt{43}}<\frac45<\frac{47}{52}
\]

prove \(\alpha<3\eta\). The first is equivalent after squaring to
\(625<688\), and the second to \(208<235\).

Consider a rotation \(\theta\) of the moving pentagon about the origin.
If its interior does not already meet the fixed kite near the hinge,
its local sector must fit inside the missing wedge. Modulo \(2\pi\), this
requires

\[
\eta-\alpha\le\theta\le\alpha-\zeta.
\]

Since \(\zeta>\alpha\), write \(\theta=-\varphi\), where necessarily

\[
0<\zeta-\alpha\le\varphi\le\alpha-\eta<2\eta.
\tag{4}
\]

An empty permitted interval would itself establish local overlap; the
following argument covers every placement in that interval.

The image of \(W\) in (2) is

\[
W_\varphi=(-w\cos\varphi,w\sin\varphi).
\]

Its second coordinate is strictly positive. The image of \(X_2\) is

\[
X_\varphi=
\left(
-\frac w2\cos\varphi-2w\sin\varphi,\;
\frac w2\sin\varphi-2w\cos\varphi
\right).
\]

Its second coordinate is strictly negative, since
\(0<\varphi<\alpha<\pi/4\). Thus the rotated boundary edge
\(W_\varphi X_\varphi\) crosses \(v=0\) at an interior point of the edge.

Solving for its horizontal coordinate gives

\[
u_0=-\frac{4w}{4\cos\varphi+\sin\varphi}.
\tag{5}
\]

The denominator is positive. Moreover,

\[
\begin{aligned}
4\cos\varphi+\sin\varphi>4
&\iff \sin\varphi>4(1-\cos\varphi)\\
&\iff \tan(\varphi/2)<1/4\\
&\iff \varphi<2\eta.
\end{aligned}
\]

This holds strictly by (4). Therefore

\[
-w<u_0<0.
\]

By (1), the crossing point lies strictly inside the fixed kite. An open
disk around it is contained in the kite and meets the interior on one
side of the moving pentagon's edge. Hence the two face interiors overlap.

The argument includes both endpoints of the locally permissible rotation
interval: all inequalities used to put \(u_0\) in the interior remain strict.

## Reflections and every mixed vertex

The fixed kite is invariant under \(J(u,v)=(-u,v)\). If an
orientation-reversing placement \(T\) of the pentagon avoided its interior,
then the orientation-preserving placement \(J\circ T\) would avoid
\(J(H)=H\). The preceding rotation argument excludes this. Thus reflected placements are also
impossible.

Coordinate permutations cover all six mixed vertices and both cross-color
pairs at each one. Every original connection between a light and a dark
face therefore forces overlapping interiors. A nonoverlapping hinging of
the intact faces must disconnect the two groups. In particular, the
polyhedron has no vertex unfolding.

## A continuous family containing the compact integer example

The compact construction belongs to a continuous family with the same
ten vertices, fifteen edges, and seven faces.

Take two coaxial tetrahedra whose horizontal sections are equilateral
triangles. The first has apex \((0,0,1)\), circumradius \(a(1-z)\),
and base at \(z=-11/30\). The second has apex \((0,0,0)\), circumradius
\(-8az\), and the same base plane; its sections are rotated by \(60^\circ\).
Here \(a>0\). At the base, the first triangle has circumradius \(41a/30\)
and the second has inradius \(44a/30\), so the first is strictly contained
in the second.

Let \(e_j\) be the three horizontal unit vectors at angles
\(0,120^\circ,240^\circ\), and \(f_j\) those at
\(60^\circ,180^\circ,300^\circ\). The boundary vertices are

\[
P=(0,0,1),\qquad
X_j=(\tfrac43a e_j,-\tfrac13),\qquad
Y_j=(\tfrac8{15}a f_j,-\tfrac1{15}),\qquad
Z_j=(\tfrac{44}{15}a f_j,-\tfrac{11}{30}).
\]

The two mixed heights follow by equating the ratio of the circumradii
to two and to one half. Radial rescaling by a positive factor changes
\(a\) while preserving the incidences, so the geometric face structure
is the same throughout this family.

**Every member with**

\[
\boxed{0<a^2<13/128}
\]

**has no vertex unfolding.**

Write \(x=a^2\). At an \(X\)-vertex,

\[
\tan\eta=\frac{\sqrt3\,a}{\sqrt{1+16x}},\qquad
\cos(2\eta)=\frac{1+13x}{1+19x},\qquad
\cos^2\beta=\frac{(4x+1)^2}{(1+x)(19x+1)}.
\]

The angle-sum obstruction follows from

\[
\cos^2(2\eta)-\cos^2\beta
=\frac{27x^2(1-5x)}{(1+x)(19x+1)^2}>0.
\tag{6}
\]

Both relevant cosines are positive. The assumed range is smaller than
\(0<x<1/5\), so the displayed sign is strict.

At a \(Y\)-vertex, the fixed kite and moving edge have the same form as
before, now with

\[
H_0=\frac{8\sqrt{4+x}}{15},\qquad
b=\frac{2\sqrt3\,a}{3},\qquad
d=\frac{2\sqrt{4+x}}{15},\qquad
w=\frac{8\sqrt3\,a}{15},
\]

and

\[
W=(-w,0),\qquad X=(-w/2,-kw),\qquad
k=\frac{\sqrt{1+16x}}{2\sqrt3\,a}.
\]

The local angles satisfy

\[
\tan\alpha=\frac{5\sqrt3\,a}{\sqrt{4+x}},\qquad
\tan\eta=\frac1{2k},\qquad
\tan\zeta=4\tan\eta.
\]

Two factorizations give precisely the needed strict comparisons:

\[
\tan^2\zeta-\tan^2\alpha
=\frac{9x(13-128x)}{(4+x)(1+16x)}>0,
\tag{7}
\]

\[
\tan^2(3\eta)-\tan^2\alpha
=
\frac{3x(1-5x)(19x+1)(185x+11)}
 {(4+x)(1+7x)^2(1+16x)}>0.
\tag{8}
\]

Here \(\tan^2\eta=3x/(1+16x)<1/3\), so \(\eta<\pi/6\) and
\(3\eta<\pi/2\). Positive-tangent comparisons in (7)-(8) therefore give
\(\zeta>\alpha\) and \(\alpha<3\eta\).

Every fitted rotation is again clockwise by an angle
\(0<\varphi<2\eta\). Its image of \(W\) is above \(v=0\).
The image of \(X\) is below that line, because

\[
\tan\varphi<\tan(2\eta)<\cot\eta=2k.
\]

The middle inequality is equivalent to \(3\tan^2\eta<1\).
The crossing point is

\[
u_0=-\frac{wk}{k\cos\varphi+\tfrac12\sin\varphi}.
\]

As before, \(0<\varphi<2\eta\) and \(1/(2k)=\tan\eta\) imply
\(-w<u_0<0\), strictly inside the fixed kite. Its reflection symmetry
excludes the reversing placements. This proves the family theorem.

For \(a=\sqrt2/8\), rotate the vertical axis to \((1,1,1)\) and scale
uniformly by \(10\sqrt3\). The resulting vertices are exactly those in
the compact coordinate list above, after relabeling the \(Y_j,Z_j\).

More generally, if \(a=\sqrt2\,t\) for a positive rational \(t\) satisfying
\(t^2<13/256\), that axis rotation followed by scale \(\sqrt3\) gives
rational coordinates. Clearing denominators gives an integer-coordinate
example. Thus there are infinitely many integer-coordinate realizations
within the proven family.


# An exact, unbounded unfolding number

We now use the twelve-vertex block of the companion note [3], rather than
the seven-face solid. For clarity, its vertices and original face cycles are

\[
\begin{aligned}
G_\tau&=(0,48\tau,8),&K_\sigma&=(48\sigma,0,-8),\\
A_{\sigma\tau}&=(3\sigma,5\tau,2),&
E_{\sigma\tau}&=(5\sigma,3\tau,-2),
\end{aligned}
\]

\[
\begin{aligned}
Q_\sigma&=(G_+,G_-,E_{\sigma,-},A_{\sigma,-},
                     A_{\sigma,+},E_{\sigma,+}),\\
R_\tau&=(K_-,K_+,A_{+,\tau},E_{+,\tau},
                     E_{-,\tau},A_{-,\tau}),\\
T_\tau&=(G_\tau,E_{+,\tau},E_{-,\tau}),\\
S_\sigma&=(K_\sigma,A_{\sigma,+},A_{\sigma,-}).
\end{aligned}
\]

Here \(\sigma,\tau\in\{-1,+1\}\). This block is embedded, star-shaped,
and topologically convex. The light faces \(Q_\pm,T_\pm\) cannot hinge
without overlap to the dark faces \(R_\pm,S_\pm\), under either
orientation. The complete proof and geometric validity are in [3]. The
argument below specifies the preserved local witnesses, so the effect of
joining blocks is explicit.

We prove Theorem 2 by constructing \(S_k\) from \(k\) copies of this block.
The counts refer to maximal connected planar faces: coplanar seams are
removed. Global star-shapedness is not asserted for \(k>1\).

## Assemble a chain of the original solids

Let \(P\) denote the twelve-vertex solid of the companion note [3],
and write \(P^{(i)}=P+(0,80i,0)\), for \(0\le i<k\).

For each \(i>0\), truncate its lower white tip at \(y=80i-40\).
For each \(i<k-1\), truncate its upper white tip at \(y=80i+40\).
The first lower tip and the last upper tip are retained.

The upper cut triangle of copy \(i\), identical to the lower cut triangle of
copy \(i+1\), has vertices

\[
C_i=(0,80i+40,8),\qquad
N_\sigma^{(i)}
  =\left(\frac{8\sigma}{9},80i+40,\frac{56}{9}\right),
\quad \sigma=\pm1.
\]

These formulas follow by intersecting the edges \(G_+G_-\) and
\(G_+E_{\sigma,+}\) with the cutting plane. Consecutive truncated solids meet
in exactly this triangle; nonconsecutive solids are disjoint. Their interiors
lie in disjoint successive \(y\)-slabs.

Each truncated solid is a ball: the cuts remove only small convex
neighborhoods of the two degree-three tips, far from every mixed vertex.
Gluing balls successively along these boundary triangles gives another ball.
Its boundary is therefore an embedded sphere.

The corresponding \(Q_+\) faces lie in the common plane \(z=8-2x\), and the
\(Q_-\) faces lie in \(z=8+2x\). Merge each chain of coplanar faces into a
single polygon. The points \(C_i\) then lie inside the single straight edge
between the two merged polygons and are suppressed as vertices.

## Exact vertices, faces, and incidences

The remaining vertices are:

- All translated \(A_{\sigma\tau}^{(i)},E_{\sigma\tau}^{(i)},K_\sigma^{(i)}\):
  ten per copy.
- The two outer tips \(G_-^{(0)}\) and \(G_+^{(k-1)}\).
- The two points \(N_+^{(i)},N_-^{(i)}\) at each of the \(k-1\) joints.

Their number is \(10k+2+2(k-1)=12k\). Multiplication of all coordinates by
nine makes every vertex integral.

There are two merged light polygons \(Q_+,Q_-\). For each sign \(\sigma\),
its boundary, starting at the upper outer tip, is

\[
\begin{split}
&G_+^{(k-1)},\ G_-^{(0)},\\
&E_{\sigma,-}^{(0)},A_{\sigma,-}^{(0)},
 A_{\sigma,+}^{(0)},E_{\sigma,+}^{(0)},N_\sigma^{(0)},\\
&E_{\sigma,-}^{(1)},A_{\sigma,-}^{(1)},
 A_{\sigma,+}^{(1)},E_{\sigma,+}^{(1)},N_\sigma^{(1)},\ \ldots,\\
&E_{\sigma,-}^{(k-1)},A_{\sigma,-}^{(k-1)},
 A_{\sigma,+}^{(k-1)},E_{\sigma,+}^{(k-1)}.
\end{split}
\]

For \(k=1\), omit all joint vertices. Each merged polygon has \(5k+1\)
vertices and is a simple disk: it is the union of successive truncated
polygons along complete boundary edges.

The other light faces are \(T_\tau^{(i)}\), two per copy. The two outer ones
remain triangles. Every other one is a convex trapezoid obtained by cutting
off its original tip. The four dark faces \(R_\pm^{(i)},S_\pm^{(i)}\) of each
copy are unchanged. Therefore \(F=2+2k+4k=6k+2\).

The original incidences remain within each block. At a joint, the only new
adjacency is the edge \(N_+^{(i)}N_-^{(i)}\) between
\(T_+^{(i)}\) and \(T_-^{(i+1)}\). Each \(N_\sigma^{(i)}\) is incident to
that pair and to \(Q_\sigma\). The two merged \(Q\) faces share exactly the
one outer-tip-to-outer-tip edge. No pair of faces acquires a second
intersection: the other faces belong to disjoint slab interiors, except for
the just-listed joint contacts.

Thus every face is a disk and every face pair meets in at most one edge or
one vertex, establishing topological convexity. Every vertex has degree
three, so \(E=3V/2=18k\). Euler's formula also gives
\(12k-18k+(6k+2)=2\).

## At least \(k+1\) components are necessary

Let \(W\) contain all light faces. For each \(i\), let
\(D_i=\{R_+^{(i)},R_-^{(i)},S_+^{(i)},S_-^{(i)}\).
These \(k+1\) groups partition all faces.

Different dark groups have no common original vertex. A connection between
\(D_i\) and \(W\) could only occur at one of that copy's original eight mixed
vertices \(A_{\sigma\tau}^{(i)},E_{\sigma\tau}^{(i)}\).

The original obstruction survives truncation and merging:

- All local face sectors at mixed vertices are unchanged. The strict
  angle-sum obstruction is unchanged, including when a triangle becomes
  a trapezoid.
- At an \(A\)-vertex, the hexagon-pair proof puts a dark-face vertex inside
  the original \(Q\) face at an ordinate between \(5\) and \(11\), or
  between \(-11\) and \(-5\), relative to its copy's center. The cuts at
  \(\pm40\) leave every such witness and an open neighborhood intact.
  Merging can only enlarge the fixed face.
- At an \(E\)-vertex, the fixed reflex face is the unchanged dark \(R\)
  face. Its witness is another mixed vertex of the light \(Q\) face;
  that vertex survives both truncation and merging.

Every original \(W\)-\(D_i\) connection therefore still forces overlapping
interiors, under every rotation and both orientation choices. Every
nonoverlapping layout has separate hinge components for \(W\) and every
nonempty \(D_i\). Thus \(\nu(S_k)\ge k+1\).

## Exactly \(k+1\) components suffice

Place the merged light faces on opposite sides of their common straight
edge using the isometric coordinates \((u,v)=(\sqrt5\,x,y)\) on each face.
The metric on either supporting plane is \(5\,dx^2+dy^2\).
The first face lies in \(0\le u\le5\sqrt5\); the second lies in
\(-5\sqrt5\le u\le0\). Their interiors are disjoint and they remain joined
along their full common edge \(u=0\).

Attach each \(T_\tau^{(i)}\) to \(Q_+\) only at

\[
E_{+,\tau}^{(i)}
\longmapsto(5\sqrt5,80i+3\tau).
\]

For its untruncated triangle, place the other two vertices at

\[
\begin{aligned}
E_{-,\tau}^{(i)}
&\longmapsto(5\sqrt5,80i+13\tau),\\
G_\tau^{(i)}
&\longmapsto(5\sqrt5+5\sqrt{85},80i+8\tau).
\end{aligned}
\]

The base has length \(10\) and the other sides length \(5\sqrt{86}\),
exactly as in the original triangle, so this is a rigid planar placement.
For a truncated face, retain only its corresponding trapezoidal subset.

Every such face lies in \(u\ge5\sqrt5\), with interior strictly to the right.
Its vertical interval is \([80i+3,80i+13]\) for \(\tau=+\), or
\([80i-13,80i-3]\) for \(\tau=-\). These intervals are pairwise disjoint.

On \(u=5\sqrt5\), the merged \(Q_+\) meets these intervals only at their
selected attachment vertices: its only points on that line are the
\(E_{+,\pm}^{(j)}\), at ordinates \(80j\pm3\).
Thus the light group is one connected nonoverlapping piece. Its point hinges
are at distinct vertices, so their connections do not cross.

Each dark group is the image under the original symmetry
\((x,y,z)\mapsto(y,x,-z)\) and translation of the untruncated four-face
light group. The \(k=1\) placement above therefore unfolds every \(D_i\)
into one piece. Translating the \(k+1\) pieces far apart proves
\(\nu(S_k)\le k+1\), completing the theorem.


# Scope, literature, and verification status

The construction and the complete lower-bound proof [4] give

\[
\boxed{F_{\min}=7,\qquad7\le V_{\min}\le10,\qquad12\le E_{\min}\le15.}
\]

These statements concern embedded, topologically convex polyhedra with
intact original faces. The lower-bound companion proves that all seven
six-face incidence types unfold, using prescribed supporting vertices
and explicit finite tables. The earlier six-vertex positive theorem
gives \(V_{\min}\ge7\), and Euler's formula with \(F\ge7\) gives
\(E_{\min}\ge12\). Exact minimum vertex and edge counts remain open.

The component theorem is unrestricted in \(k\) and gives both a lower bound
and a matching layout. The 2011 paper [1] already shows a two-piece layout
for its example. No novelty is asserted for the general idea of joining
obstruction gadgets; the exact formulas, preserved-face convention,
merged-face count, and matching \(k+1\)-piece layouts are proved here.

All stated results use pen-and-paper arguments. Computation was used for
exploration and optional exact coordinate checks, but no numerical sampling
or external certificate is a premise of the proofs. The seven-face
obstruction includes all continuous rotations, interval endpoints, and
both orientation choices. No Lean code or formal verification is supplied
for these new results. This remains a research draft awaiting external
expert review.

# References

1. Z. Abel, E. D. Demaine, and M. L. Demaine. *A Topologically Convex
   Vertex-Ununfoldable Polyhedron*. Proceedings of the 23rd Canadian
   Conference on Computational Geometry, 2011.
   <https://cccg.ca/proceedings/2011/papers/paper85.pdf>.

2. H. A. Akitaya, E. D. Demaine, D. Eppstein, T. Tachi, and R. Uehara.
   *Ununfoldable polyhedra with 6 vertices or 6 faces*. Computational
   Geometry **103** (2022), 101857. Section 5 asks the vertex minimum-size
   question. <https://doi.org/10.1016/j.comgeo.2021.101857>.

3. *A vertex-ununfoldable polyhedron with twelve vertices and eight faces*.
   Companion research draft, 9 December 2026. Its complete hand proof,
   geometric validity, and positive small-case results are in
   [the companion PDF](vertex_ununfoldability.pdf), with sources in the
   [project PR](https://github.com/vltanh/lean4-ununfoldability/pull/1).

4. *The six-face lower bound: complete classification and unfolding
   certificates*. Companion research draft, 9 December 2026.
   [Full lower-bound proof and all certificate tables](vertex_minimum_faces.pdf).
