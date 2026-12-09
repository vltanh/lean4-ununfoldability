# A vertex-ununfoldable polyhedron with twelve vertices and eight faces

**Follow-up:** the [seven-face construction](VERTEX_SEVEN_FACES.md) is
smaller, and the [minimum-face proof](VERTEX_MINIMUM_FACES.md) shows that
seven is sharp. This earlier example remains the local building block for
the [exact component-count family](VERTEX_COMPONENTS.md).

**Pen-and-paper research draft, 9 December 2026. No Lean formalization.**

The construction below has **12 vertices, 18 edges, and 8 faces**, and admits
no nonoverlapping vertex unfolding preserving its original faces. It is
embedded, star-shaped, and topologically convex: its incidence structure is
that of a truncated tetrahedron.

This improves the 20-vertex, 12-face construction of
[Abel, Demaine, and Demaine (2011)](https://cccg.ca/proceedings/2011/papers/paper85.pdf),
whose minimality was asked in Section 5 of
[Akitaya et al. (2022)](https://doi.org/10.1016/j.comgeo.2021.101857).
It does **not** determine the exact minimum. The four hexagonal faces are
concave, so the question for convex-faced polyhedra is also left open.

The [complete paper](../paper/vertex_ununfoldability.pdf) includes the
geometric validity proof, the obstruction below, a continuous family, and
lower bounds. The proof uses no numerical enumeration or external certificate.

## 1. Explicit coordinates

For signs \(\sigma,\tau\in\{-1,+1\}\), set

\[
\begin{aligned}
G_\tau&=(0,48\tau,8),&
K_\sigma&=(48\sigma,0,-8),\\
A_{\sigma\tau}&=(3\sigma,5\tau,2),&
E_{\sigma\tau}&=(5\sigma,3\tau,-2).
\end{aligned}
\]

The original faces have these boundary cycles:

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

Thus there are four hexagons and four triangles. Every hexagon is a single,
intact face. It may not be subdivided in an unfolding.

![The polyhedron and its central vertices.](../diagrams/vertex_counterexample.png)

The right panel is a clipped view of the central region. Its viewing-boundary
segments are not additional polyhedron edges.

## 2. Why this is a legitimate polyhedron

Define two convex tetrahedra

\[
\begin{aligned}
U&=\left\{(x,y,z):\frac{2|y|-24}{9}\le z\le8-2|x|\right\},\\
V&=\left\{(x,y,z):-8+2|y|\le z\le\frac{24-2|x|}{9}\right\}.
\end{aligned}
\]

Our surface is \(\partial(U\cup V)\). Each tetrahedron contains the origin
strictly. The radial exit distance from their union is the maximum of their
two positive continuous radial functions. Consequently this boundary is an
embedded sphere.

For example, the face of \(U\) in \(z=8-2x\) is the triangle
\(x\ge0,\ |y|\le48-9x\). Its part covered by \(V\) is exactly
\(x\ge3,\ |y|\le8-x\). Removing that part leaves the listed hexagon \(Q_+\).
On the face \(9z=2y-24\), the portion outside \(V\) is exactly \(y>3\);
its closure is the listed triangle \(T_+\).

Reflections in \(x=0\), \(y=0\), and the isometry
\((x,y,z)\mapsto(y,x,-z)\) give the other six faces. They have exactly the
incidences of a truncated tetrahedron. In particular they meet only as
prescribed, every vertex has degree three, and there are eighteen edges.
The [geometry note](VERTEX_GEOMETRY.md) supplies all boundary calculations.

## 3. Reduce every unfolding to two forbidden contacts

Color \(Q_+,Q_-,T_+,T_-\) light and \(R_+,R_-,S_+,S_-\) dark.
Any connected vertex unfolding must retain at least one original vertex
connection between these two nonempty groups.

The only mixed vertices are \(A_{\sigma\tau}\) and \(E_{\sigma\tau}\).
At an \(A\)-vertex, the incident faces are \(Q_\sigma,R_\tau,S_\sigma\).
At an \(E\)-vertex, they are \(R_\tau,Q_\sigma,T_\tau\).
The displayed symmetries reduce all possibilities to two contacts at

\[
A=A_{++}=(3,5,2):
\qquad Q_+\text{ with }S_+,\qquad Q_+\text{ with }R_+.
\]

We show that both contacts force overlapping interiors, even when arbitrary
planar rotations and both reflection choices are allowed. This stronger
pairwise obstruction also excludes edge hinges and does not depend on any
choice of a hinge tree.

## 4. The fixed hexagon and its open upper cap

On \(Q_+\), use the isometric planar coordinates

\[
u=\sqrt5(x-3),\qquad v=y-5.
\]

The vertex \(A\) becomes the origin, and \(Q_+\) becomes

\[
H=\bigl[
(-3\sqrt5,43),(-3\sqrt5,-53),(2\sqrt5,-8),
(0,-10),(0,0),(2\sqrt5,-2)
\bigr].
\]

Put

\[
\delta=\arctan\sqrt5.
\]

At the origin, \(H\) has reflex angle \(2\pi-\delta\). Its missing local
wedge has direction interval

\[
[-\pi/2,\ \delta-\pi/2].
\]

The following open triangle lies strictly inside \(H\):

\[
\mathcal C=
\left\{(u,v):
u>-3\sqrt5,\quad v>0,\quad v+\frac9{\sqrt5}u<16
\right\}.
\]

Indeed, it is precisely the interior of \(H\) above \(v=0\).
Its two other sides lie on the edge \(G_+G_-\) and the edge \(G_+E_{++}\).

## 5. The triangle contact is impossible

The two edge vectors of \(S_+\) at \(A\) are

\[
(0,-10,0),\qquad (45,-5,-10).
\]

Hence its interior angle \(\beta\) satisfies

\[
\cos\beta=\frac1{\sqrt{86}}
<\frac1{\sqrt6}=\cos\delta.
\]

Both angles are acute, so \(\beta>\delta\). The angle sum at a proposed
hinge is therefore

\[
(2\pi-\delta)+\beta>2\pi.
\]

Two such face sectors cannot fit around a planar point with disjoint
interiors. Thus \(Q_+\) cannot hinge to \(S_+\).

## 6. Every rotation of the other hexagon causes overlap

On \(R_+\), which lies in \(z=2y-8\), use isometric coordinates

\[
s=x-3,\qquad t=\sqrt5(y-5).
\]

At \(A=(0,0)\) its incident edge vectors are

\[
(45,-5\sqrt5),\qquad(2,-2\sqrt5).
\]

Write

\[
\varepsilon=\arctan(\sqrt5/9).
\]

The interior sector of \(R_+\) at \(A\) is the interval
\([-\delta,-\varepsilon]\). Also
\(\delta+\varepsilon<\pi/2\), because the product of the two tangents is
\(5/9<1\).

The other vertex \(A_{-+}\) of this hexagon has coordinates

\[
W=(-6,0).
\]

We now exhaust all isometries fixing the hinge.

### 6.1 Orientation-preserving placements

If the local sectors do not overlap, a rotation by \(\theta\) must fit
\([-\delta,-\varepsilon]\) into the missing wedge of \(H\). Choosing the
appropriate representative modulo \(2\pi\), this is exactly

\[
\delta-\pi/2
\le\theta\le
\delta-\pi/2+\varepsilon.
\]

The whole interval is strictly between \(-\pi/2\) and \(0\).
The image of \(W\) is

\[
W_\theta=(-6\cos\theta,-6\sin\theta)=(u,v).
\]

Consequently

\[
u\ge-6>-3\sqrt5,\qquad
0<v\le6,\qquad u<0,
\]

and therefore

\[
v+\frac9{\sqrt5}u<6<16.
\]

Thus \(W_\theta\in\mathcal C\subset\operatorname{int}H\).

### 6.2 Orientation-reversing placements

Any reversing isometry fixing the hinge is reflection in the \(s\)-axis
followed by a rotation. Reflection fixes \(W\) and changes the local sector to
\([\varepsilon,\delta]\).

Fitting this sector into the missing wedge requires

\[
-\pi/2-\varepsilon\le\theta\le-\pi/2.
\]

Set \(\theta=-\pi/2-\varphi\), where \(0\le\varphi\le\varepsilon\).
The image of \(W\) becomes

\[
W_\varphi=(6\sin\varphi,6\cos\varphi)=(u,v).
\]

Here \(u\ge0>-3\sqrt5\) and \(v>0\). Since
\(\tan\varphi\le\sqrt5/9\),

\[
v+\frac9{\sqrt5}u
=6\cos\varphi+\frac{54}{\sqrt5}\sin\varphi
\le12\cos\varphi\le12<16.
\]

Again \(W_\varphi\in\mathcal C\subset\operatorname{int}H\).

![The witness vertex is inside the fixed hexagon for every admissible rotation.](../diagrams/vertex_hinge_obstruction.png)

In both cases, a vertex of the moving nondegenerate polygon lies strictly
inside the fixed polygon. A sufficiently small neighborhood of that vertex
contains interior points of the moving polygon and lies inside the fixed
one. Hence their interiors overlap. The inequalities are strict at both ends
of each rotation interval as well.

This excludes every \(Q_+\)-\(R_+\) hinge. By symmetry, every original
light–dark contact forces overlap. A nonoverlapping unfolding would have no
connection between the two color groups, contradicting connectedness.
This proves vertex-ununfoldability.

## 7. A family and the remaining minimum-size gap

The integer example is the \(L=18\) member, scaled by \(8/3\), of the
continuous family in the [geometry note](VERTEX_GEOMETRY.md).
The same argument works for every real \(L\ge16\). The parameter changes
the geometry while retaining twelve vertices and eight faces.

Two positive theorems give lower bounds:

1. [Every sphere with at most two nontriangular faces vertex-unfolds](VERTEX_LOWER_BOUNDS.md).
2. [Every polyhedron with at most six vertices, or at most five faces,
   vertex-unfolds](VERTEX_SMALL_CASES.md). The only extra case beyond the
   first theorem is a triangular prism, handled by an explicit strip
   construction that also covers nonconvex realizations.

Writing \(V_{\min},E_{\min},F_{\min}\) for the separate minimum counts among
vertex-ununfoldable topologically convex polyhedra gives

\[
\boxed{
7\le V_{\min}\le12,\qquad
11\le E_{\min}\le18,\qquad
6\le F_{\min}\le8.
}
\]

These are separate extremal quantities; their minimizers need not coincide.
Six- and seven-face counterexamples remain possible. No minimality assertion
is made for the present twelve-vertex, eight-face construction.

## Claim and verification status

The full proof is algebraic and geometric, with both reflection choices and
all continuous rotation intervals treated explicitly. Independent agent
reviews checked the face geometry, planar obstruction, and positive results.
An optional exact-integer script checks the face coordinates and incidences;
it is not a premise of the proof.

A targeted search found the 20-vertex, 12-face construction still recorded
in the 2022 paper and no earlier copy of the present smaller construction.
Priority has not been established by external expert review. There is no
Lean code or formal verification for this new vertex result.
