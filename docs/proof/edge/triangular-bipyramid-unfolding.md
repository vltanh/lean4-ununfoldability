# Every triangular bipyramid has an edge unfolding

## Scope and status

This is a complete pen-and-paper argument for an embedded polyhedral
sphere with the triangular-bipyramid incidence

`XAB, XBC, XCA, YAB, YBC, YCA`,

where all six original faces are nondegenerate Euclidean triangles. The
two apices may be on opposite sides of the equatorial plane or on the same
side in a valid nested realization. A flat triangular cap is allowed.
The conclusion uses the repository convention: intact original faces,
whole original-edge cuts, connected retained hinges, and pairwise disjoint
face interiors. Boundary contact is permitted.

The proof does not assume geometric convexity of the bipyramid. It does
not depend on the twelve-strip conjecture or on any search experiment.
The accompanying Lean source formalizes the complete finite arithmetic
support choice, with every angle and side-order hypothesis explicit. The
geometric fan construction and its `EdgeLayout` realization are not yet
formalized. No Lean compilation or kernel verification is claimed.

## 1. Supporting fan unfoldings of a triangular mantle

Fix an apex `X` and three base vertices `A,B,C`. The three triangles
`XAB,XBC,XCA` are a **mantle**. Cut exactly one of its three apex spokes
`XA,XB,XC`, keeping the other two hinges. Its development is a fan of
three triangles about one common copy of `X`.

Let

`theta = angle AXB + angle BXC + angle CXA`,

and put `s = theta/2`. Because these are the pairwise Euclidean angles
between three nonzero spatial rays,

`0 < theta <= 2 pi`.

For completeness, the upper bound follows from the angle triangle
inequality applied through the antipodal ray:

`angle(u,v) <= angle(u,-w) + angle(-w,v)`

`             = 2 pi - angle(u,w) - angle(w,v)`.

Consequently every such fan has disjoint triangle interiors: its three
triangles occupy consecutive angular sectors whose total is at most one
turn. A total of exactly one turn may identify boundary rays but causes
no interior overlap.

Say that a base edge **supports a fan** if the whole developed fan is in
one closed half-plane bounded by that edge's line.

For each base vertex, define its total mantle corner angle:

`x_A = angle XAB + angle XAC`,

`x_B = angle XBA + angle XBC`,

`x_C = angle XCA + angle XCB`.

The three triangle angle sums give the identity

`x_A + x_B + x_C + 2s = 3 pi`.                         (1)

Call a base vertex **bad** when its total mantle angle is greater than
`pi`. All individual face angles lie strictly between zero and `pi`.

### Lemma 1: two support tests

For the edge `BC`:

1. If `x_B <= pi` and `x_C <= pi`, cutting `XA` gives a fan supported by
   `BC`.
2. If `0 < theta < 2 pi`, `x_C <= pi`, and

   `pi/2 <= angle XBC + s <= 3 pi/2`,                 (2)

   then cutting `XB` gives a fan supported by `BC`.

The analogous assertions hold after any permutation of `A,B,C`.

**Proof.** Put `B=(0,0)`, `C=(L,0)` with `L=|BC|>0`, and develop
`XBC` above it. If `r=|XB|` and `beta=angle XBC`, then
`X=(r cos(beta),r sin(beta))`, where `0<beta<pi`.
For the first assertion, the two other faces attach across `XB` and `XC`.
The two copies of `A` have heights

`|BA| sin(x_B)` and `|CA| sin(x_C)`.

Both are nonnegative under the hypotheses. All remaining vertices are
already on or above the line, so convexity of each triangle proves the
half-plane containment.

For the second assertion, develop the faces in the fan order

`XBC, XCA, XAB`.

There is one copy of `A`, one of `C`, and two copies `B,B'`. The height of
`A` is `|CA| sin(x_C)`, hence is nonnegative. Write
`beta = angle XBC` and `r = |XB|`. The initial copy `B` has height zero,
while `X` has height `r sin(beta)`. The ray `XB` has argument
`beta+pi`. The positive fan order is `XB,XC,XA,XB'`: the determinant
of `B-X,C-X` is positive because `X` is above the oriented edge `BC`.
The ray `XB'` is therefore obtained from `XB` by rotating through the
full fan angle `theta=2s`. Hence the height of
`B'` is

`r [sin(beta) - sin(beta + 2s)]`

`  = -2r cos(beta+s) sin(s)`.

Here `sin(s)>0`; also `0<beta+s<2pi`. This height is nonnegative exactly
when (2) holds. Every vertex of every triangle is therefore on or above
the base line. QED.

The endpoint test is only used below when a bad vertex exists. In that
case (1) implies `theta<2pi`, so its stated nonflat-angle hypothesis is
automatic. If `theta=2pi`, (1) gives `x_A+x_B+x_C=pi`, and the first test
already supports all three base edges.

## 2. At least two base edges admit supporting fans

### Lemma 2: two-edge support

For every spatial triangular mantle, at least two of `AB,BC,CA` each
support some fan unfolding of the mantle. The fan cut may depend on the
edge.

**Proof.** Equation (1), with `s>0`, rules out three bad vertices. There
are three cases.

**No bad vertex.** Both endpoints of every base edge have total mantle
angle at most `pi`. The first support test supplies all three edges.

**Exactly one bad vertex, say `A`.** The edge `BC` supports the fan
obtained by cutting `XA`. It remains to find support at `AB` or `AC`.
Put

`u = angle XAB`, `v = angle XAC`, so `u+v=x_A>pi`.

Since `B,C` are not bad, the endpoint support test gives `AB` or `AC`
whenever respectively `u+s` or `v+s` lies in
`[pi/2,3pi/2]`.

If `s<=pi/2`, both quantities are below `3pi/2`. If both tests failed,
we would have

`u+s < pi/2` and `v+s < pi/2`,

which imply `x_A < pi-2s < pi`, a contradiction.

If `s>=pi/2`, both quantities are above `pi/2`. If both tests failed,
we would have

`u+s > 3pi/2` and `v+s > 3pi/2`,

which imply `x_A+2s>3pi`. This contradicts (1), because `x_B+x_C>0`.
Thus at least one of `AB,AC` supports a fan, in addition to `BC`.

**Exactly two bad vertices, say `A,B`.** Equation (1) now gives

`2s < pi`.                                           (3)

Among the three spoke lengths `|XA|,|XB|,|XC|`, every vertex attaining
the maximum is not bad. Indeed, if `|XA|` is maximal, the cosine law in
`XAB` gives

`cos(angle XAB)`

`  = (|XA|^2 + |AB|^2 - |XB|^2)/(2|XA||AB|) > 0`,

and similarly `angle XAC < pi/2`. Thus `x_A<pi`. The same argument
applies to any maximum-spoke vertex. Since `A,B` are bad, `C` must have
the maximum spoke length:

`|XC| >= |XA|` and `|XC| >= |XB|`.                    (4)

Consider edge `AC`. Let

`alpha = angle XAC`, `gamma = angle AXC`.

The first inequality in (4), and the ordering of angles opposite sides
in triangle `XAC`, give

`alpha >= angle XCA`,

so `alpha >= (pi-gamma)/2`. Since `gamma` is one of the positive
summands in `theta=2s`, we also have `2s>=gamma`. Therefore

`alpha+s >= pi/2`.

On the other hand, `alpha<pi` and (3) give

`alpha+s < 3pi/2`.

The vertex `C` is not bad. The endpoint support test, cutting `XA`,
therefore supplies a fan supported by `AC`. Applying the same reasoning
to `BC`, cutting `XB`, supplies a second supported edge. QED.

## 3. Glue two supported fans on opposite sides

### Theorem: triangular-bipyramid edge unfoldability

Let `S` have the six triangular faces

`XAB, XBC, XCA, YAB, YBC, YCA`.

Apply Lemma 2 to the `X` mantle and separately to the `Y` mantle. Each
has a subset of at least two supporting edges among the same three base
edges `AB,BC,CA`. These subsets intersect. Choose a common supporting
edge `e`.

Choose for each mantle the single-spoke cut that supplies its support at
`e`. Develop its three triangles into the corresponding fan. Match the
two copies of `e`, placing the two fans in opposite closed half-planes.
This requires only a rigid motion and, if necessary, a reflection of one
whole fan.

Each fan has pairwise disjoint face interiors by the apex-angle bound.
Across the two fans, interiors are disjoint because a positive-area
triangle contained in a closed half-plane has its interior in the open
half-plane. The six faces remain connected through their retained
hinges, including the common edge `e`.

Explicitly, the original cut set consists of:

* the two equatorial edges other than `e`;
* the one chosen spoke incident with `X`;
* the one chosen spoke incident with `Y`.

The two equatorial cuts connect `A,B,C` in a path. Adding one spoke for
each apex makes a spanning tree on the five original vertices. Its dual
complement consists of the two two-hinge mantle paths joined at `e`, a
spanning tree on the six faces. Thus this is an ordinary edge-tree
unfolding of every intact original face. QED.

### A complete family of 27 trees

This proof gives a fixed finite family covering every allowed realization:
choose the retained equatorial edge in three ways, the cut `X` spoke in
three ways, and the cut `Y` spoke in three ways. These are **27 distinct
cut trees**. The geometric proof above guarantees that at least one
member unfolds for every realization. No sampling or enumeration of
continuous parameters is needed for that guarantee.

The support tests also give a direct selection procedure. For each
mantle, compute its three base-corner totals and half its apex-angle sum.
If no corner total exceeds pi, all three base edges work. If precisely
one exceeds pi, the opposite edge works and one incident edge passes the
endpoint test. If two exceed pi, the two edges incident to the remaining,
longest-spoke vertex work. Intersect the two sets of supported edges and
use the recorded spoke cuts at any common edge.

This covering family is different from the twelve Hamiltonian strips in
[the earlier local-overlap note](bipyramid-local-unfolding.md). The proof
does not settle that smaller family's separate coverage conjecture.

## 4. Flat and nested realizations

The argument uses the actual lengths and face angles of each spatial
mantle, and the three-ray inequality at each apex. It never requires the
apices to lie on opposite sides of the equatorial plane. It consequently
applies directly to a valid same-side nested realization; no reflection
of the spatial surface is needed as an intermediate step.

It also permits `theta=2pi` at a flat apex: its mantle has no bad base
vertex and all three edges are supported by the first test. The fans may
have additional boundary contacts, which the stated unfolding convention
allows. Individual triangular faces must remain nondegenerate throughout;
their positivity is part of the surface assumptions.

## 5. Consequences for the vertex and edge lower bounds

Together with the convex-faced five-face theorem, this closes every
eligible convex-faced surface with at most five vertices. The only
five-vertex three-connected planar types are the quadrangular pyramid and
the triangular bipyramid, and four vertices give the tetrahedron.

Consequently, for an edge-ununfoldable convex-faced sphere,

`V >= 6`, `E >= 10`, and `F >= 6`.

For the edge statement, Euler's identity gives `E=V+F-2>=10` from the
new vertex lower bound and the established face lower bound.

These are lower bounds, not a classification of the sharp convex-faced
minima. The later [seven-vertex construction](convex-faced-seven-vertices.md)
supplies the upper bounds `(7,13,8)`. The present result does not settle any surface with six or
more vertices and six or more faces merely from its counts.

## 6. Scope of the Lean draft and further gluing

The uncompiled module `MantleSupportChoice.lean` proves the complete
arithmetic support selection from explicit corner angles and side-order
inequalities. `BipyramidTrees.lean` gives all 27 distinct cut choices and
their primal/dual connectivity certificates. `HalfPlaneGluing.lean` proves
interior separation for two supported patches and assembles an actual
`EdgeLayout` from rigid face maps and whole-edge hinge hypotheses.

Constructing the angle data from spatial coordinates, proving the fan
height formulas, and constructing the rigid fan maps remain geometric
Lean obligations. The pen-and-paper theorem above is complete; a complete
Lean surface-unfolding theorem is not claimed.

The analogous two-supported-edges statement is false for the four-face
cap obtained by deleting a side of a convex quadrangular pyramid. See
the [exact counterexample](four-face-cap-support-obstruction.md). Thus a
larger gluing theorem requires more than applying Lemma 2 to an arbitrary
small cap.

## 6. Exact formalization boundary

[`MantleSupportChoice.lean`](../../../Ununfoldability/Edge/ConvexFaced/MantleSupportChoice.lean)
defines `MantleAngleData` using six positive base-corner angles, the
positive half-apex angle, three positive spoke lengths, the triangle
angle-sum equations, and the ordinary ordering of angles opposite sides.
It proves `two_support_tests`, `two_supported_edges`, and
`common_supported_edge_of_angle_data` without assuming any support choice
as an input.

These are arithmetic theorems. Their predicate `SupportTest` records the
sufficient inequalities in Lemma 1; it is not a predicate for an actual
placed face. The following links are proved in prose above and remain
outside this Lean source: constructing the angle record from spatial
triangles, the spherical three-ray inequality, the two fan-height
calculations, and the rigid gluing into an actual `EdgeLayout`. Thus this
file supplies a complete mathematical unfolding theorem and a precisely
scoped uncompiled arithmetic formalization, not a completed formalization
of the surface theorem.
