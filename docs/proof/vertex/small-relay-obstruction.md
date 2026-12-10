# Shrinking guarded bases and uniformly small relay patches

This note makes the small-filler reduction precise. It supplies a robust
geometric condition that a closed counterexample could use. It does not
supply the missing embedded spherical contact complex.

## 1. Exact shrinking-base theorem

For 0<a≤1 and m≥4 put

\[
K_{a,m}=\operatorname{conv}\{(-a,0),(a,0),(a+m,1),(-a-m,1)\},
\qquad p=(0,-2/3).
\]

In the following theorem the middle and leaf use the **same a**. Their
flare parameters may differ, as explained below.

**Theorem.** A copy of K_{a,m} attached at either short-base endpoint to
either short-base endpoint of a middle K_{a,m}, with disjoint interiors,
contains p strictly. Every rotation and reflection is included. The point
p and the allowed interval 0<a≤1 are independent of a.

Here is a direct verification, extending the original endpoint proof.
Set t=2/3 and δ=arctan(1/m). Place the middle port at A=(−a,0). In the
leaf frame with its attached short-base endpoint at the origin, its
interior is

\[
0<y<1,\qquad -my<x<2a+my.
\]

For an orientation-preserving avoiding placement, the rotation is π+u
with −δ≤u≤δ. Put c=cos u>0 and z=tan u. The inverse image of p is

\[
q=c(-a+tz,\ t+az),\qquad |z|\le1/m.
\]

We have 0<q_y≤t+a/m≤11/12<1, and

\[
q_x+mq_y\ge c(mt-2a-t/m)>0.
\]

The lower bound is already positive at m=4,a=1. Also

\[
q_x-mq_y
\le c[-a-mt+|t-ma|/m]<0\le2a.
\]

For an orientation-reversing avoiding placement, use the same reflected
frame as in the original proof. Its parameter satisfies 0≤w≤2δ and

\[
q=(a\cos w+t\sin w,\ t\cos w-a\sin w).
\]

The second coordinate is positive because
t>2am/(m²−1), and it is at most t<1. The first coordinate is
nonnegative, so the left sloping-side inequality is strict. Finally,
q_x−mq_y increases with w, because mt>a and 2δ<π/2. At its upper
endpoint,

\[
(q_x-mq_y)-2a
=\frac{(m^2-3)(a-mt)}{m^2+1}<0.
\]

This proves all four strict interior inequalities. Symmetry covers the
other endpoint choices. ∎

The [guarded-segment interpolation argument](uniform-convex-port-obstruction.md)
extends the theorem to any attachment points of the short base
E_a=[−a,a]×{0}.

## 2. The degenerate limit must be checked separately

At a=0 the two short-base endpoints coalesce. The limiting face is the
triangle

\[
K_{0,m}=\operatorname{conv}\{(0,0),(m,1),(-m,1)\}.
\]

Its apex angle is π−2δ rather than π−δ, so the limiting admissible
rotations are a larger set. This cannot simply be inferred from the
positive-a endpoint-angle formula.

For an avoiding apex-to-apex placement, a rotation π+u has
|u|≤2δ. Reflection adds no shapes because the triangle is isosceles.
The inverse image of p is (t sin u,t cos u). It is strictly inside the
triangle because

\[
0<t\cos u<1,
\qquad |\tan u|\le\tan(2δ)=\frac{2m}{m^2-1}<m.
\]

The last inequality holds for m≥4. Thus the same point p works at the
collapsed limit as well, with a positive margin.

## 3. Uniform tolerance for displaced hinges

**Robustness lemma.** There is η>0, independent of a∈[0,1], with the
following property. Let the middle and leaf be copies of K_{a,4}, and
choose arbitrary short-base ports u,v. If the placed leaf port is within
distance η of u, and the two interiors are disjoint, then p lies strictly
inside the leaf.

To prove this, suppose there are failing placements with displacements
tending to zero. The parameters a∈[0,1], the two port positions, and the
orthogonal transformation belong to compact sets. Take a convergent
subsequence. An interior intersection of the two limiting polygons would
persist in sufficiently close polygons, so the limit is an exact avoiding
hinge placement. Sections 1–2 put p strictly in the limiting leaf.
Interior containment persists under the converging placements, a
contradiction.

The lemma gives existence of a positive η; no explicit numerical value
is asserted here. Its uniformity is the important point: shrinking a does
not shrink the obstruction margin to zero.

### Different flare widths

For fixed a, every K_{a,M}, M≥4, contains K_{a,4} with exactly the same
short base and ports. Therefore the same η works when the middle and leaf
have **arbitrary, possibly different M≥4**: their seed copies also avoid
one another, and the seed leaf already contains p.

This statement does not allow the middle and leaf to have independently
chosen base half-widths. A proposed construction may choose a small common
a and use different flare widths throughout.

### Strictly convex marked chains

For a fixed finite relative port list −1=ξ₁<⋯<ξ_k=1, use lower vertices

\[
(aξ_i,\ \lambda a^2(ξ_i^2-1))
\]

in place of the straight short base. For sufficiently small fixed λ>0,
the same compactness argument gives a guarded strictly convex family and
a positive displacement tolerance uniformly for a∈[0,1]. At a=0 its
limit is again the triangle just checked. Increasing M preserves
containment of the seed with the same curved chain. This supplies a
rational-coordinate parametric family when the parameters are rational,
although the present proof does not specify numerical λ or η thresholds.

## 4. Why a small triangulated connector behaves like a near hinge

Let C be a connected collection of faces in a proposed planar unfolding,
and suppose

\[
\sum_{F\in C}\operatorname{diam}(F)\le\Delta.
\]

For any two attachment points of C, choose a simple path through its
retained face connections. In each visited face join its entry and exit
by a segment of length at most that face's diameter. The triangle
inequality gives distance at most Δ between the attachment points.
The bound remains valid whether the retained connections are edges or
vertices, and the path need not be a strip path.

Consequently, if Δ<η and all attachments to guarded large faces use
designated narrow ports, a connected small-face component can attach to
at most two distinct guarded faces. With three, choose any one as middle;
the other two have their designated ports within η of its attachment,
and both must contain the middle's fixed point p.

Moreover, a guarded face cannot acquire two different guarded neighbors
through two such components, or through a component and a direct narrow
hinge. The fixed point p is independent of the chosen narrow port, so
the same contradiction applies. Thus the induced graph of guarded
neighbors is still a matching.

Arbitrary cuts inside a small original relay patch cause no loophole.
Apply the diameter bound separately to each connected component that
survives in the unfolding. Its diameter sum is no greater than the sum
for the entire original patch.

## 5. A conditional global counterexample criterion

Partition a proposed surface into guarded large faces and relay patches
whose total diameter sums are below η. Take the relay patches to be the
connected components of the **possible** small-face vertex-contact graph,
so that different relay patches cannot connect directly in an unfolding.
Assume each guard/relay contact uses a designated narrow port. Allow all
possible direct guard/guard
connections involving a wide port for free, and form their connected
components W.

For a deliberately generous finite relaxation, allow a dangerous edge
between any two guards which either share a possible direct narrow contact
or both meet the same original relay patch. If **no matching of these
dangerous edges can connect the W-components**, then the surface cannot
vertex-unfold.

Indeed, an actual unfolding gives only such dangerous macro-edges, and
Section 4 proves that they form a matching. Contracting its safe
connections and surviving relay components must still produce a connected
graph. This contradicts the assumed finite infeasibility. The criterion
covers arbitrary branching, arbitrary cuts within relay patches, and
retained edges.

This is a sufficient obstruction criterion. Passing the relaxation proves
nothing about unfoldability; it ignores other global overlaps and may
allow geometrically impossible combinations.

## 6. What is still missing

No embedded, proper, topologically convex spherical realization satisfying
the infeasible matching condition has been found. In particular, ordinary
thickenings of a tree of guarded plates create extra small sidewall routes
between the attachment regions. Contracting those routes can turn a
desired star into a graph with a matching-compatible connecting path.
Suppressing those routes while retaining only two central guard faces
tends to require two faces to meet along several separated boundary
segments, violating the proper face-intersection condition.

A future metric construction may arrange relay diameter sums ≤C a for
fixed C. Uniform η would then make every sufficiently small positive a
work. This avoids needing an explicit η merely to prove existence, but
it does not replace the missing spherical construction and its verified
global contact obstruction.
