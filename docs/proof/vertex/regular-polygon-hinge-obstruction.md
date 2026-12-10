# Regular polygons give distributed hinge conflicts

This is an exact pen-and-paper obstruction for specified hinges. It is
not a closed polyhedral counterexample. Unlike the flared-trapezoid
construction, it gives conflicting port pairs around the whole boundary
of one strictly convex face.

## Theorem

Let three congruent regular n-gons have circumradius one. Attach two of
them to the third at specified corner ports. Suppose the two ports on
the middle polygon have cyclic separation k edges, where k>=1 and

\[
n>6(k+1).
\]

There is no placement with pairwise disjoint interiors, even allowing
every rotation and both reflection classes of each leaf. The leaf ports
may be any of their vertices.

In particular, for every n>=13, two adjacent middle ports form a forbidden
pair of connections. This condition is sufficient; no converse or sharp
threshold is claimed.

## Proof

Put theta=pi/n and alpha=pi-2theta, the polygon's corner angle. By a rigid
motion, arrange the two middle ports and its center as

\[
A=(-\sin(k\theta),0),\qquad B=(\sin(k\theta),0),\qquad
C=(0,\cos(k\theta)).
\]

The short boundary arc between A and B is below C. A polygon lies inside
its tangent sector at any corner. A leaf avoiding the middle polygon
must have its corner-sector interior disjoint from the middle sector.
Both sectors have angle alpha. Consequently the direction from its hinge
to its center lies within 2theta of the outward radial direction of the
middle polygon at that hinge.

At A, the leaf center therefore has the form

\[
C_A=A+(\cos\varphi,\sin\varphi),\qquad
-\frac\pi2-(k+2)\theta\le\varphi\le
-\frac\pi2-(k-2)\theta.
\]

The corresponding interval at B is its reflection in the vertical axis.
Every choice of leaf vertex gives the same possibilities, by the
rotational symmetry of a regular polygon. Reflection of a leaf introduces
no additional possibilities because of its reflection symmetry through a
vertex and the center.

Consider the fixed point

\[
p=(0,-\cos((k+2)\theta)).
\]

Write s=sin(k theta), t=cos((k+2)theta). Here t>0. The direction of
p-A=(s,-t) is -pi/2+arctan(s/t), strictly larger than every angle in
the permitted center interval. For k=1 this follows from
arctan(sin(theta)/cos(3theta))>theta; for k>=2 the interval's upper
endpoint is at most -pi/2. All angular separations in question are less
than pi. Thus distance from p is maximized at the interval's lower
endpoint. Substitution gives

\[
\begin{aligned}
\max_{C_A}\|p-C_A\|
&=\sin(k\theta)+\sin((k+2)\theta)\\
&=2\cos\theta\,\sin((k+1)\theta)\\
&<\cos\theta.
\end{aligned}
\]

The first equality can also be checked by expanding the squared distance:
at phi=-pi/2-(k+2)theta, its vertical component is zero and its horizontal
component has the displayed absolute value. The hypothesis gives
(k+1)theta<pi/6, which proves the strict inequality.

Every regular n-gon of circumradius one contains the disk of radius
cos(theta) about its center. Hence p lies strictly inside every leaf
placement attached at A that avoids the middle polygon. Reflection gives
the same conclusion for the leaf at B. The two leaf interiors therefore
overlap at p. This exhausts all placements. QED.

## A quantitative margin and rational perturbations

The argument leaves the positive distance margin

\[
\mu=\cos\theta\,[1-2\sin((k+1)\theta)]>0
\]

between p and the boundary of each leaf's inscribed disk, uniformly over
all locally permissible placements. Thus the obstruction persists under
sufficiently small independent perturbations of the three polygons and
their marked ports. This also follows directly by compactness of the
orthogonal transformations and the finiteness of the port choices.

The accompanying exact local certificate uses an integer-coordinate
13-gon near a regular one. A separate continuous-rotation replay proves
the stated two-hinge obstruction for that polygon using rational
inequalities and rigorous square-root bounds. No rounded approximation is
used as a proof of the regular-polygon theorem.

## What a global construction would still have to force

A connected unfolding may avoid every one of these adjacent-port conflicts
by changing its connection tree, using widely separated ports, routing
through other faces, or retaining suitable edges. The theorem only forbids
the stated two selected hinges. It does not make the collection of all
regular-polygon contacts a matching.

Euler's formula also prevents a spherical polyhedron made solely of these
large regular polygons with degree at least three. Small-face fillers are
necessary, and their alternative connections are precisely the escape
that a global construction must exclude. At a degree-three vertex incident
to two regular n-gons, a triangular filler's angle must be at most 4pi/n;
an equilateral triangle cannot fill that role when n>=13.
