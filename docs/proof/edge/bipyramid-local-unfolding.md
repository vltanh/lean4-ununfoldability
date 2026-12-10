# A locally nonoverlapping strip for every triangular bipyramid

**Historical approach.** The [two-supported-fans proof](triangular-bipyramid-unfolding.md)
now establishes global edge unfoldability of every triangular bipyramid using
27 specified cut trees. This note retains the separate local-strip argument
and its limitations; its unresolved twelve-strip question is not needed by
the completed bipyramid theorem.

## Proven statement

Consider an embedded polyhedral sphere with five original vertices and
the triangular-bipyramid face incidence

`DAB, DBC, DCA, EAB, EBC, ECA`.

Every face is a nondegenerate Euclidean triangle. The apices `D,E` may lie
on opposite sides of the equatorial plane, or on the same side in a valid
nested realization. Flat face subdivisions are also permitted. There is
an original-edge Hamiltonian cut path whose developed face strip has no
local overlap at any copy of an original vertex.

This is **not** an edge-unfoldability theorem: five pairs of triangles
without a common developed corner remain possible sources of overlap.

## Choose the base-vertex labels

For `v` among the three equatorial vertices, let `theta_v` be the sum of
its four face angles. The six triangles have total angle sum `6 pi`. The
angle sums at the two apices are positive. Hence

`theta_A + theta_B + theta_C < 6 pi`.

Choose an equatorial vertex `B` with `theta_B < 2 pi`. Let the other two
equatorial vertices initially be `A,C`, and put

`x = angle DAC + angle EAC`,

`y = angle DCA + angle ECA`.

The angle sums in triangles `DAC` and `EAC` give

`x + y = 2 pi - angle ADC - angle AEC < 2 pi`.

Thus at least one of `x,y` is below `pi`. Interchange `A,C` if necessary
so that `x < pi`.

## The cut and the face order

Cut the Hamiltonian path

`B -- A -- D -- C -- E`,

that is, exactly the four original edges

`AB, AD, CD, CE`.

The five retained dual adjacencies form the face path

`DAC, EAC, EAB, EBC, DBC, DAB`.

More explicitly, the successive hinge edges are `AC, AE, BE, BC, BD`.
The cut is a spanning tree, and the retained dual is a spanning tree, so
the result is one disk made from all six intact original faces.

## Every developed corner sector has angle at most 2 pi

At `B`, the only cut incident edge is `BA`, so all four corners remain in
one sector. Its angle is `theta_B < 2 pi`.

At `A`, the two cut edges are `AB, AD`. One sector consists only of face
`DAB`. The other consists of `DAC, EAC, EAB` and has angle

`x + angle EAB < pi + pi = 2 pi`.

At `C`, the cuts `CD, CE` split the four corners into two pairs:
`DAC,EAC` and `DBC,EBC`. Each pair has angle below `2 pi`.

At `D`, the cuts `DA,DC` leave one singleton corner and one pair, again
each below `2 pi`.

At `E`, the sole cut `EC` leaves the three incident corners together.
Their sum is at most `2 pi`. This last fact uses the spatial Euclidean
geometry, not merely arbitrary abstract triangle edge lengths: the three
face angles are the pairwise angles between the three nonzero rays
`EA,EB,EC`. For unit vectors `u,v,w`, the spherical angle triangle
inequality gives

`angle(u,v) <= angle(u,-w) + angle(-w,v)`

`             = 2 pi - angle(u,w) - angle(w,v)`.

Their three pairwise angles therefore sum to at most `2 pi`. Equality is
allowed for a flat apex; it causes boundary contact, not interior overlap
between the sectors.

Each triangle lies within its corner wedge. In the development, consecutive
corners in one sector occupy consecutive wedges, with total angle at most
one turn. Thus triangles that share a developed corner have disjoint
interiors. This proves the local statement.

## The remaining global overlap pairs

Number the face strip as follows:

| Index | Face |
| ---: | --- |
| 0 | DAC |
| 1 | EAC |
| 2 | EAB |
| 3 | EBC |
| 4 | DBC |
| 5 | DAB |

Ten of its fifteen face pairs share a developed corner and are settled by
the preceding argument. The remaining possible overlaps are exactly

`(0,3), (0,4), (0,5), (1,4), (1,5)`.

Some share an original vertex label, but the cut has separated the
corresponding corner copies. Local angle control says nothing about their
relative positions. Eliminating these five pairs, perhaps by choosing
among alternative labels and swapping `D,E`, remains a real geometric
proof obligation.

## The local selection conditions do not imply global nonoverlap

This limitation has an exact geometric witness, even among convex
bipyramids. In spatial coordinates take

\[
C=(0,0,0),\quad A=(1,0,0),\quad B=(-1,1,0),\qquad
p=(-7/10,3/4,0),
\]

and set `D=p+(0,0,h)`, `E=p-(0,0,h)` for positive `h`. Since

\[
p=\frac1{20}A+\frac34B+\frac15C,
\]

the point `p` is strictly inside `ABC`, and the resulting sphere is the
boundary of a convex triangular bipyramid.

Consider the limit `h=0`, used only to compute a strict planar overlap.
All six individual face triangles remain nondegenerate in this limit,
although the spatial surface itself is flat. Place the three `E`-faces
in their original positions within `ABC`. The developed first and last
triangles of the strip are then

\[
T_0=\operatorname{conv}\{(0,0),(1,0),(-7/10,-3/4)\},
\]

\[
T_5=\operatorname{conv}\{(0,-1),(-1,1),(-3/4,7/10)\}.
\]

The first is the reflection of `DAC` across `AC`. The last is the
reflection of `DAB` across `BC`: the consecutive pair `DBC,DAB` retains
the hinge `BD` and develops as the reflection of that whole pair.

The point

\[
q=(-13/50,-119/250)
\]

has barycentric coordinates, in the displayed vertex orders,

\[
q=\frac{679}{3750}(0,0)+\frac{691}{3750}(1,0)
  +\frac{238}{375}(-7/10,-3/4)
\]

and

\[
q=\frac{147}{200}(0,-1)+\frac{49}{200}(-1,1)
  +\frac1{50}(-3/4,7/10).
\]

Each triple consists of positive coefficients summing to one. Thus
`q` lies strictly inside both triangles. All developed vertices vary
continuously with `h` near zero, since the individual face triangles
are nondegenerate there. This strict interior overlap persists for all
sufficiently small positive `h`, giving genuine embedded examples.

The local selection conditions hold as well. At `h=0`,
`theta_B = 2 * angle ABC < 2 pi`, while
`x = 2 * arctan(15/34) < pi`; both inequalities persist by continuity.
Swapping `D,E` leaves all intrinsic triangle data unchanged and therefore
does not remove the overlap for these fixed base labels.

Consequently, the local inequalities and the freedom to swap apices do
not eliminate even the pair `(0,5)`. This does **not** disprove that some
member of all twelve strips always unfolds: other base-label choices
remain available. A global selection argument among those choices is
still missing.

## Discovery experiment, not a certificate

All cut paths of this form give twelve distinct trees: six permutations of
the three equatorial labels and the two orders of the apices. An exploratory
floating-point script tested all twelve on 20,000 random metrics. Every
sample had at least one apparently nonoverlapping member. This supports a
candidate reduction; it does not prove the twelve trees cover all metrics.

The experiment is reproducible from `scripts/edge/discovery/bipyramid_search.py` and
`scripts/edge/discovery/bipyramid_strips.py`. The latter uses NumPy's `default_rng(712)`,
sets `A=(0,0,0), B=(1,0,0)`, samples the coordinates of `C` as
`(Uniform(-10,10), 10^Uniform(-5,2), 0)`, samples the two apex horizontal
coordinates as independent standard normals times a common
`10^Uniform(-3,3)` scale, and samples positive/negative apex heights with
magnitudes `10^Uniform(-5,3)`. Tests use floating-point triangle development
and a separating-axis tolerance of `1e-8`. Some samples are poorly
conditioned. No exact-arithmetic or interval certificate was produced for
this random experiment.

An earlier six-tree idea used cuts `{AD,AE,AB,BC}` with the six permutations
of the equatorial labels. It is insufficient. The exploratory run with
seed `20261210` found a failing metric at sample 1808; the full coordinates
and passing alternative trees are recorded in
`data/edge/discovery/bipyramid_broom_counterexample.json`. A simpler integer-coordinate
version also numerically defeats all six of those trees:

`A=(0,0,0), B=(20,0,0), C=(30,12,0),`

`D=(-94,6,2), E=(120,106,-25)`.

These opposite-side apices over a nondegenerate triangle give an embedded
sphere. The numerical failure of the six proposed nets is useful for
avoiding an incorrect universal lemma; an exact overlap certificate for
that particular metric has not been claimed here.
