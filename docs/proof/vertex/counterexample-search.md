# Focused search for a convex-faced vertex counterexample

Research checkpoint, 10 December 2026. **No closed convex-faced
vertex-ununfoldable polyhedron has been found.** The work below strengthens
the available obstructions and records reproducible unsuccessful searches.
The [current bounds and positive theorems](convex-faced-frontier.md) remain
unchanged. No Lean formalization, build, or compilation was performed.

## 1. A new obstruction around an entire polygon boundary

The [regular-polygon theorem](regular-polygon-hinge-obstruction.md) proves:

> Three congruent regular n-gons cannot form a nonoverlapping prescribed
> two-hinge chain when the middle ports are k boundary edges apart and
> n>6(k+1). Every leaf rotation, reflection, and corner choice is covered.

For adjacent ports this applies to every n>=13. It supplies forbidden port
pairs around the whole face boundary, rather than just along one short
trapezoid base. It remains a prescribed-hinge obstruction: an unrestricted
unfolding may choose other connections.

The proof is short. Put theta=pi/n and circumradius one. Every permissible
leaf center remains within 2theta of the outward radial direction at its
hinge. A fixed point lies at distance at most

\[
2\cos\theta\sin((k+1)\theta)<\cos\theta
\]

from every such center. The right side is the leaf's inradius. Thus the
same point is strictly inside both leaves in every permissible placement.
The proof gives the positive margin
cos(theta)[1-2 sin((k+1)theta)], and therefore persists under small
perturbations.

There is also a concrete integer-coordinate 13-gon with the same
adjacent-port property. Its
[certificate](../../../data/vertex/counterexample_search/integer_13gon_uniform.json)
uses 13 rational common points. **338 exact universal leaf-containment
checks** cover 13 middle-edge choices, both ends of each edge, and every
one of the 13 leaf corners. Consequently all 2,197 choices of a middle
edge and two leaf corners are obstructed. These checks cover continuous
rotation intervals, not sampled orientations. The input is a local polygon
gadget, explicitly not an embedded polyhedral sphere.

## 2. Narrow bases can shrink without losing the obstruction

The [uniform port theorem](uniform-convex-port-obstruction.md) extends the
trapezoid obstruction to every marked point of its short base, to finite
strictly convex perturbations of that base, and to heterogeneous flare
widths.

The [shrinking-base theorem](small-relay-obstruction.md) treats

\[
K_{a,m}=\operatorname{conv}\{(-a,0),(a,0),(a+m,1),(-a-m,1)\},
\qquad 0<a\le1,\quad m\ge4.
\]

The same point (0,-2/3) is forced inside each avoiding leaf. The collapsed
triangle at a=0 is checked separately, because its allowed rotations are
different. Compactness then supplies a positive tolerance for displaced
hinges, uniform as a tends to zero. Interacting guards use a common a;
their flare widths may differ.

This addresses a concrete closure difficulty. A path through small filler
faces moves its two attachment points by at most the sum of their
diameters. If a possible filler component has sufficiently small total
diameter and touches only designated narrow ports, it cannot connect
three large guarded faces. Such fillers transmit the obstruction even
when they are cut internally. The note gives the precise conditional
global criterion and the remaining metric-realization requirement.

No numerical value of the uniform displacement tolerance is claimed.
Its existence could suffice in a construction whose relay sizes tend to
zero, but such a complete spherical construction is still missing.

## 3. The obstruction test includes every connected layout

The [global hinge-conflict reduction](global-hinge-conflict-reduction.md)
introduces every possible face-pair hinge at every shared original vertex.
Retained edges are covered by their endpoint equalities; branching and
multiway hinges are included. Source noncrossing is deliberately omitted
from this necessary-condition test, enlarging the allowed class.

Two selected hinges are forbidden only after a geometric proof excludes
every placement of their incident faces. Connectedness plus these conflicts
gives a finite Boolean obstruction problem. Exact infeasibility would rule
out every vertex unfolding. A surviving selection proves only that this
necessary test has not excluded a layout.

The strengthened model also enforces **transitivity at each source
vertex**. If F meets G there and G meets H there, their corner images
coincide, so F also meets H there. These implied contacts can create a
conflict that a selected-tree-only model misses. In this mode the full
coincidence graph is checked; it need not be a tree. An extracted spanning
tree is only a connectivity witness.

The [continuous leaf certificate](universal-leaf-certificate.md) makes
local geometric inputs exact. For each polygon side and each reflection
class, it maximizes a linear expression over the entire allowed rotation
arc. Only its endpoint values and a possible interior cosine maximum
need checking. Rational interval bounds obtained by integer square roots
certify the inequalities. The public checker rejects inexact coordinates
and invalid planar convex polygons. Its current scope is hinge corners
between 90 and 180 degrees; failure outside or inside that scope is
inconclusive.

LP and MILP routines are discovery tools. Positive discrete selections
are independently replayed. A numerical assertion of infeasibility is
explicitly marked unproved; it cannot establish a counterexample. Exact
CNF export is supplied for a future candidate requiring an UNSAT proof.

## 4. What was searched

| Geometric inputs | Valid cases | Outcome |
| --- | ---: | --- |
| Convex 13-face refinements of the earlier concave seven-face obstruction, with varied cut positions | 1,206 | Every case has a checked supporting face chain; 16 distinct support profiles occurred |
| Rational projective zonohedra, with 30, 42, or 56 quadrilateral faces | 36 | Every case has a checked connected Euler support selection |
| Thin nonconvex star-polygon frusta with triangulated caps | 24 | Every case unfolds; the [whole fan-capped family is now excluded by a proof](fan-capped-frusta.md) |
| Orthogonal spheres whose rectangular originals contain T-junctions and flat marked corners | 21 | Every case has a checked original-face unfolding certificate |
| **Total** | **1,287** | **No geometric counterexample candidate survives** |

These are finite search outcomes, not evidence of an exhaustive theorem
for arbitrary larger surfaces. The refinement search tried 1,281 parameter
sets, of which 1,206 gave convex subdivisions. The rectangle search rejected
an additional nonmanifold voxel shape before considering unfolding.

The rectangle inputs have 10--30 faces and 14--39 vertices; 18 contain
T-junctions. Their embedding, sphere topology, proper pairwise face
intersections, and three-connectivity were checked. The familiar
[orthogonal grid theorem](https://arxiv.org/pdf/cs/0509054) allows additional
cuts through original faces and therefore does not by itself settle this
particular class of intact rectangular originals.

Separately, 60 abstract quadrilateral support assignments admitted Euler
selections. On 24 noncubic spherical maps with faces of size three through
six, 48 narrow/wide markings admitted connected selections both before
and after transitive coincidence closure. **No metric realization is
claimed for these abstract markings.** In fact all 48 fail the necessary
parity test under the thin-guard corner bounds described below. They are recorded as tests of an
overpermissive obstruction model, not as realizable candidate polyhedra.

The [manifest](../../../data/vertex/counterexample_search/manifest.json)
records all counts and the archive digest. The
[compressed replay archive](../../../data/vertex/counterexample_search/search_replays.json.gz)
contains the coordinates or construction parameters, original face lists,
support selections, and complete transitive hinge selections.

## 5. Filters that prevent misleading candidates

The [narrow-matching limitations](narrow-matching-limitations.md) show that
the selected-hinge matching relaxation always has an escape on cubic maps
under its stated marking condition, and on triangle/quadrilateral maps
with at least two wide corners per face. These are limitations of that
specific relaxation, not general unfolding theorems. The conclusions do
not automatically extend to transitive coincidence closure.

There is also a local realization test. If a vertex's cyclic corner list
has narrow angles alpha_i close to pi and wide angles close to zero, then
an odd number of narrow corners requires

\[
\pi\le\sum_{i\text{ narrow}}(\pi-\alpha_i)
       +\sum_{i\text{ wide}}\alpha_i.
\]

To prove it, follow the outgoing unit edge rays around the vertex,
reversing the sign after each narrow corner. Consecutive signed rays have
the displayed small angular distances. With an odd number of reversals,
the path joins a unit vector to its antipode, so the spherical triangle
inequality gives the bound. For the positive-base trapezoid family every
error is at most arctan(1/4), so degrees at most 12 require even narrow
parity. Arbitrary filler faces need their actual angle bounds; the
collapsed triangle has a different narrow-angle deficit.

Finally, a degree-three vertex with convex incident faces is locally
convex: its three face sectors form a simplicial cone boundary, a planar
neighborhood, or a two-half-plane crease in the degenerate cases.
[Rybnikov's Theorem 8 and Corollary 9](https://arxiv.org/pdf/cs/0703030)
therefore imply that an embedded compact sphere with convex faces and
degree three everywhere is geometrically convex. A construction intended
to exploit spatial nonconvexity must have a higher-degree vertex. This
does not exclude cubic vertex counterexamples in general, because
unrestricted vertex unfoldability of geometrically convex polyhedra has
not been proved here.

## 6. The exact remaining gap

We have robust local obstructions and an exact way to turn globally forced
conflicts into an ununfoldability proof. We do **not** have an embedded
proper spherical realization whose full connection choices force those
conflicts. Small filler faces, widely separated ports, and alternate
branches remain the main escape routes. Higher-order geometric conflicts
may also be needed when every two-hinge test survives.

The next meaningful candidate must supply both a valid spatial surface
and a certified obstruction covering all its connected layouts. Neither
an impossible strip path nor an abstract infeasible marking without a
metric realization will be reported as a counterexample.

No publication-priority claim is made for these local lemmas or the
finite encoding. The unrestricted question remains open in this work.
