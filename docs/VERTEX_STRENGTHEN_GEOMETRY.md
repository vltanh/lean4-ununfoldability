# A seven-face vertex-ununfoldable polyhedron: exact geometry

This note supplies the three-dimensional validity and incidence proof for the
**ten-vertex, fifteen-edge, seven-face** construction. The complete planar
obstruction is in [VERTEX_SEVEN_FACES.md](VERTEX_SEVEN_FACES.md).
Everything below is a pen-and-paper argument.

## 1. Ten integer vertices and seven original faces

Indices are in \(\mathbb Z/3\mathbb Z\). Set

\[
\begin{aligned}
P&=(10,10,10),\\
X_0&=(0,-5,-5),&
X_1&=(-5,0,-5),&
X_2&=(-5,-5,0),\\
Y_0&=(-2,0,0),&
Y_1&=(0,-2,0),&
Y_2&=(0,0,-2),\\
C_0&=(-11,0,0),&
C_1&=(0,-11,0),&
C_2&=(0,0,-11).
\end{aligned}
\]

The original face cycles are

\[
\begin{aligned}
Q_i&=(P,X_{i+1},Y_i,X_{i+2}),\\
R_i&=(C_{i+1},C_{i+2},Y_{i+2},X_i,Y_{i+1}),\\
T&=(C_0,C_1,C_2).
\end{aligned}
\]

Thus there are **three concave quadrilaterals, three concave pentagons, and
one triangle**. The reflex corner of \(Q_i\) is \(Y_i\); the reflex corner of
\(R_i\) is \(X_i\). These are seven intact faces, without subdivisions.

Their supporting planes are

\[
Q_i:\ 5x_i-3x_{i+1}-3x_{i+2}=-10,\qquad
R_i:\ x_i=0,\qquad
T:\ x_0+x_1+x_2=-11.
\]

## 2. The solid is a union of two convex tetrahedra

Write \(s=x_0+x_1+x_2\), and define

\[
\begin{aligned}
A&=\{s\ge-11,\quad 5x_i-3x_{i+1}-3x_{i+2}\ge-10
                        \text{ for }i=0,1,2\},\\
B&=\{s\ge-11,\quad x_i\le0\text{ for }i=0,1,2\}.
\end{aligned}
\]

The second solid is the coordinate tetrahedron

\[
B=\operatorname{conv}\{(0,0,0),C_0,C_1,C_2\}.
\]

For the first, let \(D_i\) be the cyclic permutations of
\((-1/4,-43/8,-43/8)\). Then

\[
A=\operatorname{conv}\{P,D_0,D_1,D_2\}.
\]

Indeed, the three upper inequalities can be written
\(8x_i-3s\ge-10\). Their common equality point is \(P\).
On the base \(s=-11\), they are \(x_i\ge-43/8\), giving exactly the
three vertices \(D_i\).

The base triangle \(D_0D_1D_2\) lies strictly inside the relative interior of
\(T=C_0C_1C_2\), since all coordinates of every \(D_i\) are negative.
The union's bottom face is therefore the single original triangle \(T\).

### Exposed part of an \(A\)-face

Consider the \(A\)-face in

\[
5x_0-3x_1-3x_2=-10.
\]

On this plane, if \(x_1,x_2\le0\), then \(x_0<0\), so membership in \(B\)
is equivalent to \(x_1,x_2\le0\). Its intersection boundaries meet the
original triangular face at \(X_1,X_2\), and the intersection of both
coordinate planes is \(Y_0\). Removing the covered negative-quadrant portion
leaves exactly the simple concave quadrilateral

\[
Q_0=(P,X_1,Y_0,X_2).
\]

The coordinate permutations give \(Q_1,Q_2\).

### Exposed part of a \(B\)-face

Consider the \(B\)-face \(x_0=0\), originally the triangle with vertices
\((0,0,0),C_1,C_2\). Within that triangle, membership in \(A\) is equivalent to

\[
5x_1-3x_2\ge-10,\qquad
5x_2-3x_1\ge-10.
\]

The third \(A\)-inequality is automatic there. The two displayed lines meet
at \(X_0=(0,-5,-5)\), and meet the coordinate axes at \(Y_1,Y_2\).
The covered portion is the quadrilateral
\((0,0,0),Y_1,X_0,Y_2\). Removing it gives exactly

\[
R_0=(C_1,C_2,Y_2,X_0,Y_1).
\]

Again coordinate permutations give the other two pentagons. This proves
the full seven-face boundary description of \(\partial(A\cup B)\).
In particular, no face has a hole.

## 3. Embeddedness, star-shapedness, and topological convexity

The point \((-1,-1,-1)\) is strictly inside both tetrahedra. Each ray from
this point exits each tetrahedron at a positive, continuous radial distance.
For the union, the exit distance is the maximum of those two distances.
Consequently \(\partial(A\cup B)\) is an embedded sphere and the solid is
star-shaped.

For distinct \(i,j,k\), the nonempty intersections of pairs of faces are

\[
\begin{aligned}
Q_i\cap Q_j&=PX_k,\\
R_i\cap R_j&=C_kY_k,\\
Q_i\cap R_j&=Y_iX_j\qquad(i\ne j),\\
R_i\cap T&=C_{i+1}C_{i+2}.
\end{aligned}
\]

The pairs \(Q_i,R_i\) and \(Q_i,T\) are disjoint. The plane equations and
the exposed-polygon descriptions above verify all these intersections
directly; there are no additional contacts.

There are therefore \(3+3+6+3=15\) edges, every vertex has degree three,
and

\[
V=10,\qquad E=15,\qquad F=7.
\]

The incidence structure is precisely that of a **cube with one vertex
truncated**. The three quadrilaterals meet at the untruncated opposite
vertex \(P\); their opposite cube faces are the three pentagons; the added
triangle \(T\) meets those three pentagons. Truncating a vertex of an
ordinary convex cube gives a convex realization of the same incidences.
Thus the example is topologically convex.

## 4. The color cut and the two planar cases

Color the three quadrilaterals \(Q_i\) light. Color the three pentagons
\(R_i\) and the triangle \(T\) dark.

At \(P\) all faces are light, and at each \(C_i\) all faces are dark. The
only mixed vertices are

\[
X_i:\ Q_{i+1},Q_{i+2},R_i,\qquad
Y_i:\ Q_i,R_{i+1},R_{i+2}.
\]

Coordinate permutations act transitively on each of these two kinds of
vertex, and interchange the two same-colored incident faces. Hence only
two pairwise obstruction calculations are needed.

At \(X_i\), the dark pentagon has reflex angle \(2\pi-2\eta\), with
\(\tan\eta=1/4\). The light quadrilateral angle \(\beta\) obeys

\[
\cos\beta=\frac{12}{\sqrt{187}},\qquad
\cos(2\eta)=\frac{15}{17},
\]

and

\[
\cos^2(2\eta)-\cos^2\beta=\frac{27}{3179}>0.
\]

Both angles are acute, so \(\beta>2\eta\). Their interior angle sum exceeds
\(2\pi\), excluding every light-dark hinge at \(X_i\).

At \(Y_i\), after applying the same scale \(\sqrt2\) to the two isometric
planar coordinate systems, the light quadrilateral is

\[
H=[(0,4\sqrt{43}),(-5,-\sqrt{43}),(0,0),(5,-\sqrt{43})],
\]

and the dark pentagon is

\[
K=[(-13,-9),(9,-9),(0,0),(-2,-8),(-4,0)].
\]

The identified hinge is the origin. Write

\[
\alpha=\arctan(5/\sqrt{43}),\qquad
\eta=\arctan(1/4),\qquad\zeta=\pi/4.
\]

Every locally permissible orientation-preserving placement of \(K\) is a
clockwise rotation by an angle \(\varphi\) with

\[
0<\zeta-\alpha\le\varphi\le\alpha-\eta<2\eta.
\]

The last inequality follows from

\[
\frac{5}{\sqrt{43}}<\frac45<
\frac{47}{52}=\tan(3\eta).
\]

The rotated edge from \((-4,0)\) to \((-2,-8)\) crosses \(v=0\) at

\[
u=-\frac{16}{4\cos\varphi+\sin\varphi}.
\]

Since \(0<\varphi<2\eta\), its denominator is greater than \(4\), and thus
\(-4<u<0\). This entire open interval is strictly inside \(H\).
The edge point inside the other polygon forces positive interior overlap.
Reflection symmetry \(u\mapsto-u\) of \(H\) reduces every reversing placement
to the already excluded preserving case.

Every original light-dark contact is therefore impossible without overlap.
A connected vertex unfolding would need such a contact, so none exists.

## 5. A continuous family containing the compact example

For any \(a>0\), take two coaxial triangular tetrahedra with apex heights
\(1\) and \(0\), cross-sectional circumradius slopes \(a\) and \(8a\),
and common base plane \(z=-11/30\). Rotate their equilateral base directions
by \(\pi/3\) relative to each other.

The smaller base has circumradius \(41a/30\), while the larger base has
inradius \(44a/30\). Hence the former is strictly inside the latter.
Their union has the same seven-face incidence structure. Its mixed rings
have heights and circumradii

\[
X:\quad z=-\frac13,\quad r=\frac{4a}{3},\qquad
Y:\quad z=-\frac1{15},\quad r=\frac{8a}{15}.
\]

The same proof works throughout

\[
0<a^2<\frac{13}{128}.
\]

For \(x=a^2\), its angles satisfy

\[
\tan\alpha=\frac{5\sqrt3a}{\sqrt{4+x}},\qquad
\tan\eta=\frac{\sqrt3a}{\sqrt{1+16x}},\qquad
\tan\zeta=4\tan\eta.
\]

Here \(\eta<\pi/6\), since \(\tan^2\eta=3x/(1+16x)<1/3\).
Thus \(3\eta\), \(\alpha\), and \(\zeta\) all lie in \((0,\pi/2)\), where
the tangent comparisons below preserve the angle ordering.

The first obstruction follows from

\[
\cos^2(2\eta)-\cos^2\beta
=\frac{27x^2(1-5x)}{(1+x)(19x+1)^2}>0.
\]

The second uses the exact comparisons

\[
\tan^2(3\eta)-\tan^2\alpha
=\frac{3x(1-5x)(19x+1)(185x+11)}
 {(x+4)(7x+1)^2(16x+1)}>0,
\]

\[
\tan^2\zeta-\tan^2\alpha
=\frac{9x(13-128x)}{(x+4)(16x+1)}>0.
\]

Thus \(\alpha<3\eta\) and \(\alpha<\zeta\), giving the same strictly
interior edge crossing under all fitted rotations.

The compact integer example is the member \(a=\sqrt2/8\), so
\(a^2=1/32\). Rotating its axis to \((1,1,1)\) and applying the common
scale \(10\sqrt3\) produces the ten coordinates at the start of this note.
No computation or parameter sampling is a premise of the proof.
