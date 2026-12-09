# Exact hinge obstruction for an integer ten-vertex, seven-face construction

This pen-and-paper proof covers every rotation and both orientation choices.
No sampling, numerical certificate, or Lean formalization is used. The
three-dimensional construction and geometric validity proof are in
[the geometry note](VERTEX_STRENGTHEN_GEOMETRY.md).

## 1. Integer coordinates, faces, and the color cut

Let \(e_1,e_2,e_3\) be the coordinate unit vectors, and put

\[
P=(10,10,10),\qquad
X_i=5e_i-5(1,1,1),\qquad
Y_i=-2e_i,\qquad Z_i=-11e_i.
\]

Thus the three \(X_i\) are the permutations of \((0,-5,-5)\).
These are ten distinct integer-coordinate vertices.

For each cyclic permutation \((i,j,k)\) of \((1,2,3)\), the faces are

\[
Q_i=(P,X_j,Y_i,X_k),\qquad
R_i=(Z_j,Z_k,Y_k,X_i,Y_j),\qquad
B=(Z_1,Z_2,Z_3).
\]

There are three white quadrilaterals \(Q_i\), three dark pentagons \(R_i\),
and one dark triangle \(B\). Their supporting planes are

\[
Q_i:\quad 5x_i-3x_j-3x_k=-10,\qquad
R_i:\quad x_i=0,\qquad
B:\quad x_1+x_2+x_3=-11.
\]

The incidence structure is that of a **cube with one vertex truncated**:
the \(Q_i\) are the three unchanged quadrilateral faces at the opposite
cube vertex, the \(R_i\) are the three pentagons, and \(B\) is the new
triangle. This supplies a direct convex realization of the combinatorics.

The only mixed vertices are \(X_i,Y_i\). Their incident faces are

\[
X_i:\quad R_i,Q_j,Q_k,\qquad
Y_i:\quad Q_i,R_j,R_k.
\]

Permuting coordinates preserves the construction. It therefore suffices
to exclude one white–dark pair at \(X_1\) and one at \(Y_1\).
We will exclude these contacts even under arbitrary planar isometries,
including reflections.

Any connected vertex unfolding must retain some original connection
between the nonempty white and dark groups. Once both representative
pair types are impossible, connectedness is impossible.

## 2. At \(X_1\): a strict angle sum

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

## 3. At \(Y_1\): a fixed concave kite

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

## 4. Every locally permissible rotation forces an edge crossing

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

## 5. Reflections and every mixed vertex

The fixed kite is invariant under \(J(u,v)=(-u,v)\). If an
orientation-reversing placement \(T\) of the pentagon avoided its interior,
then the orientation-preserving placement \(J\circ T\) would avoid
\(J(H)=H\). Section 4 excludes this. Thus reflected placements are also
impossible.

Coordinate permutations cover all six mixed vertices and both cross-color
pairs at each one. Every original connection between a white and a dark
face therefore forces overlapping interiors. A nonoverlapping hinging of
the intact faces must disconnect the two groups. In particular, the
polyhedron has no vertex unfolding.

## 6. A continuous family containing the compact integer example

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
\(3\eta<\pi/2\). Positive-tangent comparisons in (7)–(8) therefore give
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
Section 1, after relabeling the \(Y_j,Z_j\).

More generally, if \(a=\sqrt2\,t\) for a positive rational \(t\) satisfying
\(t^2<13/256\), that axis rotation followed by scale \(\sqrt3\) gives
rational coordinates. Clearing denominators gives an integer-coordinate
example. Thus there are infinitely many integer-coordinate realizations
within the proven family.

## 7. An additional ratio-six family


The same obstruction mechanism gives a related continuous family with the
same ten-vertex, seven-face incidence structure. Start with
two coaxial tetrahedra whose horizontal sections are equilateral triangles.
The first has apex \((0,0,1)\), base at \(z=-1\), and circumradius
\(a(1-z)\). The second has apex \((0,0,0)\), base at \(z=-1\),
circumradius \(-6az\), and its triangles are rotated through \(60^\circ\).
Here \(a>0\).

If \(e_j\) are the three unit vectors in the horizontal plane at angles
\(0,120^\circ,240^\circ\), and \(f_j\) those at
\(60^\circ,180^\circ,300^\circ\), the ten boundary vertices are

\[
P=(0,0,1),\qquad
X_j=(\tfrac32a e_j,-\tfrac12),\qquad
Y_j=(\tfrac6{11}a f_j,-\tfrac1{11}),\qquad
Z_j=(6a f_j,-1).
\]

The face types and incidence structure are unchanged for every \(a>0\).
The geometric construction note proves this directly.

**The same obstruction works whenever**

\[
\boxed{0<a^2<1/11.}
\]

Write \(x=a^2\). At an \(X\)-vertex, the notch half-angle and adjacent
quadrilateral angle satisfy

\[
\tan\eta=\frac{2a}{\sqrt{3(1+9x)}},\qquad
\cos^2\beta=\frac{3(3x+1)^2}{(1+x)(31x+3)}.
\]

Consequently

\[
\cos^2(2\eta)-\cos^2\beta
=\frac{28x^2(1-11x)}{(1+x)(31x+3)^2}>0.
\tag{6}
\]

All cosines are positive in this range, proving the same angle-sum
obstruction.

At a \(Y\)-vertex, the kite's dimensions are

\[
H_0=\frac{6\sqrt{4+x}}{11},\qquad
b=\frac{3\sqrt3\,a}{4},\qquad
d=\frac{9\sqrt{4+x}}{44},\qquad
w=\frac{6\sqrt3\,a}{11}.
\]

The moving edge still has endpoints
\(W=(-w,0)\) and \(X=(-w/2,-kw)\), now with

\[
k=\frac{\sqrt{3(1+9x)}}{4a},\qquad
\tan\alpha=\frac{11a}{\sqrt{3(4+x)}},\qquad
\tan\zeta=\frac{3\sqrt3\,a}{\sqrt{1+9x}}.
\]

In particular \(1/(2k)=\tan\eta\). The two needed angle inequalities
follow from the exact identities

\[
\tan^2\zeta-\tan^2\alpha
=\frac{x(203-1008x)}{3(1+9x)(4+x)}>0,
\]

and

\[
\tan^2(3\eta)-\tan^2\alpha
=
\frac{x(1-11x)(31x+3)(649x+69)}
 {27(1+9x)(1+5x)^2(4+x)}>0.
\tag{7}
\]

Here \(\eta<\pi/6\), so \(3\eta<\pi/2\), and the positive-tangent
comparisons give \(\zeta>\alpha\) and \(\alpha<3\eta\).
Also \(\alpha<\pi/4\) and \(k>1\) throughout \(0<x<1/11\).
Every locally fitted rotation therefore still has \(0<\varphi<2\eta\).
The edge crossing is now

\[
u_0=-\frac{wk}{k\cos\varphi+\tfrac12\sin\varphi},
\]

and the same half-angle calculation gives \(-w<u_0<0\).
Reflection symmetry again handles every reversing isometry.

Taking \(a=\sqrt2/6\), rotating the vertical axis to \((1,1,1)\), and
scaling uniformly by \(44\sqrt3\) gives the larger integer variant
\[
P=(44,44,44),\quad X_i=33e_i-33(1,1,1),\quad
Y_i=-12e_i,\quad Z_i=-132e_i.
\]
The compact integer example in Sections 1–5 instead has cone-slope ratio
eight: \(a=\sqrt2/8\) and \(b=\sqrt2\). Its separate proof above is
fully explicit; it is not being identified with a member of the ratio-six
subfamily.

## Scope

This improves the upper bounds to \(V_{\min}\le10\), \(E_{\min}\le15\),
and \(F_{\min}\le7\). Combined with the established lower bounds, it gives

\[
7\le V_{\min}\le10,\qquad
11\le E_{\min}\le15,\qquad
6\le F_{\min}\le7.
\]

The exact minima are not determined by this argument. The attempted
general theorem for at most three nontriangular faces remains unproved;
the present example has six nontriangular faces.
