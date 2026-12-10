# Convex faces: exact local obstructions and limits of their extension

This is a pen-and-paper research note. It does **not** construct a closed
convex-faced vertex-ununfoldable polyhedron. It proves exact obstructions
for prescribed hinge connections, identifies a general criterion for such
three-face obstructions, and rules out two direct ways to close the strongest
gadget into a sphere. No finite sampling of rotations is used.

All polygons below are closed planar regions with positive area. Overlap
means intersection of their interiors. A leaf is a polygon attached to the
middle polygon at one specified vertex, with every planar rotation and
reflection allowed. A prescribed three-face chain retains both specified
hinges. An unrestricted vertex unfolding of a polyhedron is free to choose
different original connections; that distinction is essential.

## 1. Three identical convex trapezoids can block a prescribed chain

For real \(m\ge4\), let

\[
K_m=\operatorname{conv}\{A=(-1,0),B=(1,0),
 C=(m+1,1),D=(-m-1,1)\}.
\]

The narrow base is \(AB\). Attach a copy of \(K_m\) by one of its narrow-base
vertices at \(A\), and another copy by one of its narrow-base vertices at
\(B\). Every face is strictly convex.

**Theorem 1.** These three prescribed hinged faces have no planar placement
with pairwise disjoint interiors. In fact, every placement of either leaf
that avoids the middle trapezoid contains

\[
p=(0,-2/3)
\]

strictly in its interior.

### A slightly more general parameter statement

The same conclusion holds with \(p=(0,-t)\) whenever

\[
m>1,\qquad
\frac{2m}{m^2-1}<t<1-\frac1m. \tag{1}
\]

For every \(m\ge4\), choosing \(t=2/3\) satisfies (1):
\(2m/(m^2-1)\le8/15<2/3\), while \(1-1/m\ge3/4\).

### Proof, including every orientation

Reflection in the vertical axis exchanges \(A\) and \(B\), fixes \(p\), and
preserves the middle trapezoid. It therefore suffices to treat the leaf
attached at \(A\). The two possible narrow-base vertices of a leaf are
likewise equivalent when reflections are allowed.

Put the leaf's attached narrow-base corner at its local origin. Its region
is

\[
L_m=\operatorname{conv}\{(0,0),(2,0),(m+2,1),(-m,1)\},
\]

whose interior is given exactly by

\[
0<y<1,\qquad -my<x<2+my. \tag{2}
\]

Let \(\delta=\arctan(1/m)\). Both the middle polygon and the unrotated leaf
have tangent sectors \([0,\pi-\delta]\) at their respective attached
corners. If their tangent-sector interiors intersect, the polygons already
overlap near the hinge. Consequently, an orientation-preserving placement
that avoids the middle polygon must rotate the leaf through

\[
\pi+u,\qquad -\delta\le u\le\delta.
\]

The coordinates of \(p\) in this leaf's frame are

\[
q=(-\cos u+t\sin u,\ \sin u+t\cos u).
\]

Set \(c=\cos u>0\) and \(z=\tan u\in[-1/m,1/m]\). Then

\[
q_x=c(-1+tz),\qquad q_y=c(t+z).
\]

Condition (1) gives

\[
0<q_y\le t+1/m<1,
\]

and

\[
q_x+mq_y
=c\bigl[(mt-1)+(t+m)z\bigr]
\ge c\bigl(mt-2-t/m\bigr)>0.
\]

Also \(q_x<0\), since \(t<1<m\), so \(q_x-mq_y<0<2\).
Thus all four inequalities in (2) are strict.

For an orientation-reversing placement, first reflect the leaf in its local
horizontal axis. Its tangent sector is then \([-\pi+\delta,0]\).
Avoiding the middle sector restricts the subsequent rotation to
\(-w\), with \(0\le w\le2\delta\), modulo \(2\pi\). The inverse image of
\(p\) in the original leaf is now

\[
q=(\cos w+t\sin w,\ t\cos w-\sin w).
\]

Because \(m>1\), we have \(2\delta<\pi/2\), and

\[
\tan w\le\tan(2\delta)=\frac{2m}{m^2-1}<t.
\]

Hence \(0<q_y\le t<1\). Moreover,

\[
0<q_x\le\sqrt{1+t^2}<\sqrt2<2.
\]

These inequalities again imply (2). Both leaves therefore contain the same
point \(p\) in their interiors, proving the theorem. \(\square\)

This is an obstruction with three congruent convex faces and no hierarchy
of face sizes. The strict bounds give a continuous family, rather than an
isolated equality case.

## 2. An explicit trapezoid with two triangular leaves

A second example isolates the mechanism particularly transparently. Take

\[
K=\operatorname{conv}\{(-1,0),(1,0),(2,1),(-2,1)\}
\]

and attach, at each endpoint of its short base, the obtuse vertex of a
triangle congruent to

\[
T=\operatorname{conv}\{(0,0),(-20,-5),(20,-5)\}.
\]

Every leaf placement avoiding \(K\) contains \(p=(0,-4)\) strictly.
To see this at \(A=(-1,0)\), put \(a=\arctan4\), so the leaf's hinge
angle is \(\theta=2a\). The middle tangent sector is \([0,3\pi/4]\).
All locally nonoverlapping leaf sectors contain the open angular interval

\[
(2\pi-2a,\ 3\pi/4+2a).
\]

The direction of \(p-A=(1,-4)\) is \(2\pi-a\), strictly inside this
interval because

\[
3a>5\pi/4,
\qquad
4>\tan(5\pi/12)=2+\sqrt3.
\]

The triangle's opposite side is at distance 5 from the hinge. Consequently
every point in its open tangent sector at distance less than 5 lies in its
interior. Since \(\lVert p-A\rVert=\sqrt{17}<5\), the claim follows.
Reflection gives the same conclusion at \(B=(1,0)\). Reflected placements
of this isosceles triangle are already included in its rotational family.

## 3. Exactly which two ports can support a three-face obstruction?

Two distinct vertices \(A,B\) of a convex polygon \(K\) are **weakly
antipodal** if some nonzero linear functional attains its minimum at \(A\)
and its maximum at \(B\). Other points may share either extremum.

**Theorem 2.** For a fixed convex middle polygon and two distinct specified
hinge vertices, the following are equivalent:

1. The vertices are weakly antipodal.
2. Every pair of convex leaf polygons, of arbitrary sizes and with arbitrary
   specified hinge vertices, admits a three-face placement with disjoint
   interiors.

If the vertices are not weakly antipodal, two congruent isosceles triangular
leaves suffice to obstruct every placement. They can be chosen so that one
fixed point belongs to both leaves in every placement avoiding the middle
polygon.

**Proof of sufficiency.** Place \(K\) in its supporting strip
\(\ell(A)\le\ell(x)\le\ell(B)\). A convex leaf has a supporting line
through its specified vertex, so rotate it into \(\ell(x)\le\ell(A)\).
Place the other leaf in \(\ell(x)\ge\ell(B)\). The three interiors are
disjoint. The strip has positive width because \(K\) has positive area.

**Proof of necessity.** Let \(C_A,C_B\) be the closed tangent cones of
\(K\) at the respective vertices, translated to the origin. Consider the
two open sets

\[
U=A-\operatorname{int}C_A,
\qquad V=B-\operatorname{int}C_B.
\]

If these sets were disjoint, a separating line would give a nonzero linear
functional \(\ell\) with \(\ell(x)\le c\le\ell(y)\) for
\(x\in U,y\in V\). Taking limits to the apices yields
\(\ell(A)\le c\le\ell(B)\). Scaling along the cones then gives
\(\ell(C_A)\ge0\) and \(\ell(C_B)\le0\). Since
\(K-A\subset C_A\) and \(K-B\subset C_B\), this makes \(A\) a minimum
and \(B\) a maximum of \(\ell\) on \(K\), contrary to the hypothesis.
Thus choose \(p\in U\cap V\).

At either hinge, write the middle tangent sector as \([l,r]\), with width
at most \(\pi\). A leaf sector of width \(\pi-\varepsilon\) that avoids
the middle must lie in the complementary sector. The intersection of all
permitted leaf sectors contains

\[
[l+\pi+\varepsilon,\ r+\pi-\varepsilon].
\]

Since \(p-A\) and \(p-B\) are strictly inside the reflected middle
cones, choose \(\varepsilon>0\) small enough that both directions remain
strictly inside these intervals. Use congruent isosceles triangles with this
apex angle and altitude

\[
R>\max\{\lVert p-A\rVert,\lVert p-B\rVert\}.
\]

Each triangle contains the part of its open apex cone at distance less
than \(R\). Thus both leaves necessarily contain \(p\) in their
interiors. Reflection introduces no new shape placements for an isosceles
triangle. \(\square\)

**Consequence.** No three-face chain with a triangular or parallelogram
middle face can be obstructed by two convex leaves attached at distinct
vertices. Every pair of vertices of either middle shape is weakly antipodal.
In particular, adjacent vertices of a square cannot replace the two short-base
vertices of the trapezoid examples.

### 3.1 The exact polygon classes with unrestricted port compatibility

Here a polygon's listed vertices are its actual extreme vertices: consecutive
edges are not collinear. Thus each interior angle lies strictly between
zero and \(\pi\).

**Theorem 3.** Every pair of distinct vertices of a convex polygon is weakly
antipodal if and only if the polygon is a triangle or a parallelogram.
Consequently, every other convex polygon has two adjacent vertices at which
two congruent isosceles triangular leaves can obstruct a prescribed
three-face chain.

**Proof.** First consider adjacent vertices \(A,B\), with interior angles
\(\alpha,\beta\). Choose coordinates \(A=(0,0)\), \(B=(1,0)\), with the
polygon above the horizontal axis. A functional attaining its minimum at
\(A\) and maximum at \(B\) must, after positive rescaling, have the form

\[
\ell(x,y)=x+b y.
\]

The tangent cones at \(A\) and \(B\) contain the whole translated polygon.
Checking the two cone generators at each endpoint therefore shows that
these are supporting extrema exactly when

\[
b\ge-\cot\alpha,\qquad b\le\cot\beta.
\]

The interval of allowable \(b\) is nonempty exactly when

\[
\cot\alpha+\cot\beta
=\frac{\sin(\alpha+\beta)}{\sin\alpha\sin\beta}\ge0,
\]

or equivalently \(\alpha+\beta\le\pi\).

If all vertex pairs of a convex \(n\)-gon are weakly antipodal, this
inequality holds for all \(n\) adjacent pairs. Summing yields

\[
2(n-2)\pi\le n\pi,
\]

so \(n\le4\). If \(n=4\), all four inequalities must be equalities.
The consecutive interior angles are supplementary, hence both pairs of
opposite sides are parallel. The polygon is a parallelogram.

Conversely, every two vertices of a triangle are supporting extrema for a
suitable functional. In a parallelogram, adjacent vertices are weak
extrema for a functional constant on the other pair of sides, and opposite
vertices can be chosen as strict extrema. This proves the equivalence.
If the polygon is neither type, at least one adjacent pair fails the
criterion; Theorem 2 supplies the two congruent triangular leaves.
\(\square\)

This classification concerns arbitrary prescribed ports and arbitrary
convex leaves. It does not say that a polyhedron containing any other
face type fails to unfold. A global unfolding may avoid the obstructed
ports entirely.

The classification of these vertex sets as triangles or parallelograms is
classical: it is the planar case of the antipodal-set theorem of
[Danzer and Grunbaum (1962)](https://doi.org/10.1007/BF01193107).
It is also stated explicitly in Section 5 of
[Schurmann and Swanepoel (2006)](https://msp.org/pjm/2006/228-2/pjm-v228-n2-p08-p.pdf).
The proof above is included to make the application to prescribed
unfolding ports self-contained; no novelty is claimed for that classification.

## 4. Two direct spherical constructions are ruled out

### 4.1 A sphere made entirely from the identical trapezoids

The edge lengths of \(K_m\), for \(m\ge4\), are

\[
2,\quad 2m+2,\quad\sqrt{m^2+1},\quad\sqrt{m^2+1}.
\]

They distinguish a base edge from a leg. If every face of a closed
polyhedral sphere were congruent to \(K_m\), then base edges and legs would
alternate around every vertex: each incident corner has one of each.
Every vertex degree would therefore be even. Topological convexity requires
degree at least three, hence every degree would be at least four.

But a spherical quadrangulation satisfies

\[
\sum_v(4-\deg v)=8,
\]

contradicting that conclusion. Therefore no topologically convex spherical
polyhedron consists entirely of these congruent trapezoids. Additional face
types, or a different geometry with coincident edge-length classes, are
necessary for this route.

### 4.2 An ordinary capped prism of the identical trapezoids

Suppose all lateral faces are \(K_m\), their narrow bases make one convex
\(n\)-gonal cap, and their wide bases make the other, with \(n\ge3\).
Write corresponding cap vertices as \(A_i,B_i\). Parallel corresponding
edges and their length ratio force

\[
B_{i+1}-B_i=(m+1)(A_{i+1}-A_i),
\qquad B_i=(m+1)A_i+t.
\]

All legs have length \(\sqrt{m^2+1}\), so

\[
\lVert mA_i+t\rVert=\sqrt{m^2+1}.
\]

Intersecting this sphere with the first cap plane puts all \(A_i\) on one
circle of radius

\[
R\le\sqrt{1+1/m^2}.
\]

The cap is a convex cyclic polygon with all side lengths equal to 2, hence
is regular. Therefore

\[
R=\frac1{\sin(\pi/n)}\ge\frac2{\sqrt3}.
\]

These inequalities require \(m\le\sqrt3\). They rule out every member
\(m\ge4\) of Theorem 1 before any unfolding is considered. Thus capping
the flaring lateral faces as an ordinary prism is not a realizable construction.

## 5. What remains to obtain an unrestricted obstruction

Theorem 1 supplies a forbidden pair of connections: a middle trapezoid cannot
simultaneously connect through both narrow-base vertices to compatible
narrow-base corners of two congruent leaves. It does not forbid either
connection individually, and it does not prevent attachments at wide-base
vertices or retained edges.

A complete counterexample would need an embedded, closed, convex-faced
surface for which **every** connected admissible pattern of original
connections forces one of these forbidden triples. Branching patterns,
multiple faces at a hinge, attachments at other corners, and retained-edge
blocks all remain available. Absence of one strip path is insufficient.

The triangular-leaf gadget in Section 2 cannot be promoted merely by filling
the rest of a sphere with triangles while keeping its one quadrilateral as
the only nontriangular face. The established
[two-exceptional-face strip theorem](proof/vertex/lower-bounds.md) gives an
unfolding for every such completion. It must choose connections that avoid
the prescribed obstructed chain. Fully triangulating a proposed surface
also restores a vertex unfolding by the simplicial-manifold theorem below.

Shared edge lengths impose a separate realization constraint. In Section 2,
the two edges of a triangular leaf at its hinge have length \(5\sqrt{17}\),
whereas the middle trapezoid's incident edge lengths are 2 and \(\sqrt2\).
Those faces cannot share an edge at the hinge. In a topologically convex
completion the hinge must consequently have degree at least four, since at
a cubic vertex every pair of incident faces shares an incident edge.

These are precise limits on the constructions attempted here. The local
obstructions are proved; the required global forcing surface is not.

## Primary literature used to delimit the problem

- Demaine, Eppstein, Erickson, Hart, and O'Rourke,
  [*Vertex-Unfoldings of Simplicial Manifolds*](https://jeffe.cs.illinois.edu/pubs/pdf/vunfold.pdf):
  every connected triangulated 2-manifold has a vertex unfolding. Their
  construction uses facet paths; such paths need not exist for general
  polygonal-faced polyhedra. Thus failure of a facet path cannot itself
  establish unrestricted vertex-ununfoldability.
- Garcia, Gutierrez, Ruiz, and Winslow,
  [*Vertex Unfoldings of Orthogonal Polyhedra: Positive, Negative, and
  Inconclusive Results*](https://andrewwinslow.com/papers/vufortho-cccg18.pdf),
  CCCG 2018: their negative construction uses nonconvex faces and controls
  several possible connecting sequences. It illustrates why a local gadget
  must be accompanied by an exhaustive connection argument.

No novelty claim is made for the general support-line ideas. The exact
coordinates, inequalities, and realization exclusions above are derived
in this note.
