# Geometry of the residual nine-vertex support models

This is a pen-and-paper supplement to the small-map support search. It does
**not** claim an unconditional vertex-count minimum by itself. The map
catalogue, the completeness of the available weak support models, and the
strip-unfolding lemma remain separate inputs.

The useful outcome is a geometric resolution of residual models for
`V9E14_002` through `V9E14_006` and four fifteen-edge maps. Some apparent
failures may occur only in flat
limits; those limits supply an additional weak support pair. They must not
be discarded by assuming that every non-hull corner is strictly reflex.

All vertex and face numbers below are the zero-based labels in
`data/vertex/minima/minima_support_e14_results.json.gz`. A trail entry `(f,u,v)` means
that face `f` uses the pair of ports `u,v`.

## 1. Elementary tools, including flat corners

### 1.1. A boundary-chain fact

Suppose a simple polygon has exactly three convex-hull vertices `a,b,c`,
in that cyclic order. A non-hull vertex `v` on the boundary chain from
`a` to `b` has barycentric coordinates

\[
v=\alpha a+\beta b+\gamma c,
\qquad \alpha,\beta>0,\quad\gamma\ge0,
\quad\alpha+\beta+\gamma=1.
\tag{1}
\]

Indeed, a point on either of the other two hull sides must occur on that
side's boundary chain. Otherwise two disjoint boundary arcs have
interlacing endpoints on a supporting line, contradicting simplicity.
The coefficient `gamma` can vanish: then `v` is a flat point of the hull
side `ab`. This is the only flat case allowed by (1).

When `gamma=0`, the pair `(v,c)` is a **weak support pair**: the line `ab`
supports the polygon at `v`, and its parallel translate through `c`
supports it at the other end. The resulting slab has positive width.
Closed slabs suffice when unfolding forbids intersections of face
interiors and permits boundary contacts.

For a pentagon with two omitted vertices, a vertex on this hull side
need not have a flat polygon corner: its next edge can turn into the
triangle. The support-pair conclusion uses membership in the hull side,
not a claim that its corner angle equals pi.

### 1.2. A local coplanarity test

Let `a,b,c,d` be four distinct points, and suppose

\[
y\in\operatorname{conv}\{a,b,d\},\qquad
x\in\operatorname{conv}\{a,b,c\}\cap
       \operatorname{conv}\{c,d,y\},\qquad x\ne c.
\tag{2}
\]

If the coefficient of `d` in the first inclusion is positive, then
`a,b,c,d` are coplanar. Otherwise their affine coordinates would be
well-defined; the coordinate belonging to `d` is zero on the first
triangle containing `x`, and positive throughout the second triangle
except at `c`. This would give `x=c`.

There is a convex-quadrilateral version. If `a,b,y,d` occur cyclically
as the four vertices of a convex quadrilateral, then `y,d` lie strictly
on the same side of its hull edge `ab`. The same supporting-linear-
functional argument applies to the two triangles in (2), without a
representation of `y` inside a triangle.

### 1.3. From a coplanarity conclusion to a weak pair

If the only possible global hull vertices are four points, they form a
tetrahedron. Suppose the preceding test puts another vertex in one of
its facet planes. Exact triangular face-hull inclusions can then put
further vertices in that plane.

If a face has triangular hull `a,b,c`, with `a,b` in this supporting
plane and `c` outside it, every vertex of that face lying in the plane
must lie on `ab`. Thus each such omitted vertex `v` supplies `(v,c)` as
an additional weak support pair. No strict-reflex assumption is needed.

### 1.4. Shared-edge exclusion, at any valence

Two distinct faces sharing an edge cannot both have corner angle at
least pi at the same endpoint. A strictly reflex corner contains the
backward extension of that edge in its relative interior. A flat corner
has another boundary edge on that extension. Two such corners therefore
give overlapping interiors, an edge running through another face, or
two distinct edges overlapping. Each violates embeddedness.

In particular, two triangular-hull quadrilaterals cannot both omit a
common endpoint of their shared edge. This exclusion applies regardless
of the degree of that vertex.

## 2. The three-pentagon configuration in `V9E14_004`

The three pentagons are

\[
\begin{aligned}
P_4&=(0,4,2,3,8),&\operatorname{hull}(P_4)&=(4,2,3),\\
P_5&=(0,4,5,6,7),&\operatorname{hull}(P_5)&=(4,5,6),\\
P_6&=(1,3,8,7,6),&\operatorname{hull}(P_6)&=(1,3,6).
\end{aligned}
\tag{3}
\]

The triangle `(0,7,8)` adjoins all three pentagons. Its three vertices
are cubic in the surface graph. The remaining faces are the triangles
`(1,2,3)`, `(1,5,6)` and the quadrilateral `(1,2,4,5)`.

**Claim.** In every valid spatial realization of (3), at least one of
the following additional weak support pairs is available:

| Face | Additional pair |
|---|---|
| `P4` | `(2,0)` or `(2,8)` |
| `P5` | `(5,0)` or `(5,7)` |
| `P6` | `(1,7)` or `(1,8)` |

The claim is independent of the quadrilateral's hull type.

### 2.1. Coincident planes

If all three pentagon planes coincide, all nine vertices are coplanar,
which cannot give an embedded three-dimensional sphere.

If exactly two coincide, their common plane meets the third plane in a
line. For example, if `P4` and `P5` are coplanar, then `3,6,7,8` are
collinear in `P6`. Its hull is the nondegenerate triangle `(1,3,6)`, so
`7,8` are flat points on `3--6`. This gives `(1,7)` and `(1,8)`.
The other two choices give the corresponding pairs in the table.

### 2.2. Three distinct planes with dependent normals

The pairwise intersection lines are

\[
L_4=\operatorname{line}(0,4),\quad
L_3=\operatorname{line}(8,3),\quad
L_6=\operatorname{line}(7,6).
\tag{4}
\]

If the three planes have a common line, all three vertices of `(0,7,8)`
lie on it, contradicting nondegeneracy. Otherwise the lines in (4) are
parallel and distinct.

In the plane of `P4`, take an affine coordinate equal to zero on `L4`
and one on `L3`. Formula (1), applied to vertex `0`, forces the coordinate
of `2` to be negative. Applied to `8`, it forces the same coordinate to
exceed one. This is impossible.

### 2.3. Three distinct planes meeting at a point

Let their common point be `O`. If `O` equals one of the outer vertices
`3,4,6`, the claim follows immediately. For instance, if `O=4`, then
`8` lies on the hull side `3--4` of `P4`, and `7` lies on the hull side
`4--6` of `P5`. These give `(2,8)` and `(5,7)`.

It remains to consider `O` distinct from `3,4,6`. Apply an invertible
affine coordinate change so that

\[
O=(0,0,0),\qquad 3=e_1,\quad4=e_2,\quad6=e_3.
\]

This coordinate change is used only to test simplicity and reflex
corners; both are invariant under an invertible affine map of a face.
The inner vertices have coordinates

\[
8=t_3e_1,\qquad0=t_4e_2,\qquad7=t_6e_3.
\tag{5}
\]

The hull and simple-polygon conditions force

\[
2=(-A,-B,0),\quad5=(0,-C,-D),\quad1=(-E,0,-F),
\qquad A,B,C,D,E,F>0.
\tag{6}
\]

For example, both `0` and `8` belong to the triangle with vertices
`e2,2,e1`. If the first coordinate of `2` were positive, its intersection
with the second coordinate axis would consist only of `e2`, forcing
`0=4`. If it were zero, the actual edge `4--2` would contain the distinct
vertex `0`, violating simplicity. Hence that coordinate is negative;
the second coordinate is treated using `8` and the actual edge `2--3`.
The other two pentagons give the remaining four strict signs.

The same hull inclusions give

\[
t_3<1,\qquad t_4<1,\qquad t_6<1.
\tag{7}
\]

Simplicity of `P4` requires at least one of `t3,t4` to be positive.
Otherwise its nonadjacent edges `3--8` and `4--0` both contain `O`.
Likewise `P5` requires one of `t4,t6` positive, and `P6` requires one of
`t3,t6` positive. Thus **at least two** of the three numbers are positive.

On the other hand, at vertex `0`, the corner of `P4` is strictly reflex
exactly when `t3>0`, and the corner of `P5` is strictly reflex exactly
when `t6>0`. For example, in the first two coordinate axes the turn at
`0` in `P4` has determinant

\[
\det((-t_3,t_4),(0,1-t_4))=-t_3(1-t_4).
\]

Its sign, together with (7), proves the assertion. At `7`, the analogous
two reflex conditions are `t4>0` and `t3>0`; at `8`, they are `t4>0` and
`t6>0`. An embedded cubic vertex cannot have two strictly reflex incident
face corners. Consequently **at most one** of `t3,t4,t6` is positive.
This contradiction finishes the claim.

### 2.4. Finite strip completion

Every simple quadrilateral has at least one supporting diagonal. Thus
the quadrilateral `(1,2,4,5)` supplies `(1,4)` or `(2,5)`. The following
six parameterized trails complete the proof without an exhaustive
geometry search. In each row the seven faces in the face order use the
seven consecutive pairs of vertices in the vertex walk.

| Flat pair and range of `v` | Quadrilateral pair | Face order | Vertex walk |
|---|---|---|---|
| `P4: (2,v)`, `v=0,8` | `(1,4)` | `0,4,1,2,5,3,6` | `7,v,2,1,5,4,1,3` |
| `P4: (2,v)`, `v=0,8` | `(2,5)` | `0,4,1,6,2,5,3` | `7,v,2,3,1,6,5,2` |
| `P5: (5,v)`, `v=0,7` | `(1,4)` | `0,5,2,1,4,6,3` | `8,v,5,1,2,3,1,4` |
| `P5: (5,v)`, `v=0,7` | `(2,5)` | `0,5,2,6,1,4,3` | `8,v,5,6,1,3,2,5` |
| `P6: (1,v)`, `v=7,8` | `(1,4)` | `0,6,1,4,3,2,5` | `0,v,1,2,4,1,5,4` |
| `P6: (1,v)`, `v=7,8` | `(2,5)` | `0,6,1,3,2,5,4` | `0,v,1,2,5,6,4,2` |

Each face occurs once. Apart from the indicated quadrilateral and flat
pairs, every pair joins vertices of an actual triangular hull.
Therefore the geometry above closes all five `V9E14_004` residuals,
including flat and coplanar limits. Thirty separately expanded trails
for the original five models are also recorded in
`data/vertex/minima/minima_construction_flat_trails.json`.

## 3. The other residuals with actual triangular hulls

The following table gives the coplanarity test (2), the facet containing
all vertices except the listed apex, and one sufficient extra weak pair.
Failure numbers are zero-based positions in the original search output.

| Map and failure | `(a,b,c,d;y,x)` in (2) | Exceptional apex | Sufficient flat pair |
|---|---|---|---|
| `003`, failure 1 | `(1,2,3,4;5,0)` | `7` | face 6: `(1,7)` |
| `003`, failure 3 | `(4,5,3,2;1,0)` | `7` | face 6: `(5,7)` |
| `006`, failure 0 | `(0,3,2,4;5,1)` | `7` | face 4: `(5,7)` |
| `006`, failure 1 | `(4,5,2,3;0,1)` | `7` | face 4: `(5,7)` |

In every row the required positive coefficient follows from (1). The
four remaining possible global hull vertices are `{2,3,4,7}`.
Consequently the coplanarity conclusion is with an actual tetrahedral
facet, and the other exact triangle-hull inclusions propagate it to all
vertices except the apex.

For `003`, failure 4, when the quadrilateral `(1,2,4,5)` has actual hull
of size four, its hull edge `1--2` puts `4,5` strictly on the same side.
The shared vertex `0` belongs to both triangles `(1,2,3)` and `(3,4,5)`.
The quadrilateral version of the coplanarity test again puts every vertex
except `7` in the facet plane `(2,3,4)`, giving face 6 the pair `(5,7)`.

### The separate `002`, failure 0 case

Here the only possible global hull vertices are `1,2,3,4`. The hexagon
has hull `(4,2,3)`, so `0,5,8` lie in the tetrahedral facet `(2,3,4)`.
The quadrilateral `(1,4,5,6)` has hull `(1,4,6)`. Since `5` lies in the
supporting plane and `1` does not, (1) puts `6` in that plane and makes
`5` a flat point of `4--6`. Thus this face has the additional weak pair
`(1,5)`, which already suffices. In particular, this model need not be
geometrically impossible.

### All six `005` residuals are impossible

For failures 0, 1 and 2, quadrilaterals
`(0,3,1,8)` and `(1,6,7,8)` both omit vertex `1` and share edge `1--8`.
For failures 3, 4 and 5, quadrilaterals `(1,3,2,4)` and `(1,4,5,6)`
both omit vertex `1` and share edge `1--4`. Section 1.4 excludes every
case, independently of how the hexagon's four-port model is refined.

The supplementary JSON also retains augmented trails discovered before
this shorter exclusion; those trails are not needed for these cases.

## 4. Remaining actual-quadrilateral hull refinements

The remaining `006` four-port residual closes by the quadrilateral version of the
coplanarity test. This section assumes the stated four points are the
**actual** hull vertices, not merely four conservatively selected ports.

| Residual | Actual hull quadrilateral | Two triangles sharing vertex `1` | Consequence |
|---|---|---|---|
| `006`, failure 2 | pentagon hull `(0,3,4,5)` | `(0,3,2)`, `(2,4,5)` | all except `7` in facet `(2,3,4)`; face 4 adds `(5,7)` |

Hull vertices `4,5` lie strictly on the same side of the hull edge
`0--3`. If `0,2,3,4` were not coplanar, the linear functional vanishing
on plane `(0,3,2)` would have the same strict sign at `4,5`. The
intersection of the displayed triangles would then be only `2`, whereas
they both contain the distinct vertex `1`.

## 5. Four fifteen-edge maps

Each map in this section has one residual model. Its data are in
`data/vertex/minima/minima_support_residuals.json`.

### 5.1. `V9E15_059`: immediate shared-edge exclusion

Quadrilaterals `F3=(0,3,1,8)` and `F6=(1,6,7,8)` both have actual
triangular hulls omitting `1`. They share edge `1--8`, so Section 1.4
excludes this model.

### 5.2. `V9E15_033`: one complementary notch

The nontriangular faces and their actual hulls are

| Face | Boundary | Hull |
|---|---|---|
| `F4` | `(0,3,1,8)` | `(0,3,8)` |
| `F5` | `(1,3,2,4)` | `(1,2,4)` |
| `F6` | `(0,3,2,5,6)` | `(0,3,6)` |
| `F7` | `(1,5,6,7,8)` | `(6,7,8)` |

The quadrilateral `F4` has angle at least pi at `1`. Because it shares
edge `1--8` with `F7`, the latter's corner at `1` is strictly convex.

If either omitted vertex `1,5` of `F7` lies on its hull side `6--8`,
we obtain `(1,7)` or `(5,7)` immediately. Otherwise both are strictly
inside the hull triangle. The complementary notch

\[
N=(8,1,5,6)
\]

is then a simple positive-area quadrilateral. Its angle at `1` is
`2*pi` minus the strictly convex angle of `F7`, hence is reflex.
Consequently

\[
1\in\operatorname{int}\operatorname{conv}\{8,5,6\}.
\]

We also have `1` in triangle `(0,3,8)` and `5` in triangle `(0,3,6)`;
the latter inclusion has positive coefficient at `6` by (1). The local
coplanarity test forces `0,3,6,8` into one plane `Pi`. Both face hull
triangles are nondegenerate, so `0,1,2,3,5,6,8` all lie in `Pi`.

If `4` is outside `Pi`, face `F5` puts its omitted vertex `3` on the
hull side `1--2`, giving the weak pair `(3,4)`. If `4` lies in `Pi`,
then `7` must lie outside it; otherwise every vertex is coplanar. Face
`F7` now puts both `1,5` on `6--8`, giving the pairs already considered.
Thus one of the following three pairs is always available:

\[
F_5:(3,4),\qquad F_7:(1,7),\qquad F_7:(5,7).
\tag{8}
\]

### 5.3. `V9E15_057`: an affine-height sign argument

The relevant hulls are

\[
\begin{array}{c|c|c}
&\text{boundary}&\text{actual hull}\\\hline
F_3&(0,3,4,5)&(3,4,5)\\
F_4&(0,5,6,7)&(0,6,7)\\
F_5&(1,4,5,6)&(1,4,5)\\
F_6&(1,6,7,8)&(6,7,8)\\
F_7&(0,3,2,1,8)&(3,2,1).
\end{array}
\]

We prove that at least one of

\[
F_4:(5,7),\qquad F_7:(0,2),\qquad F_7:(8,2)
\tag{9}
\]

is a weak support pair arising from a vertex on a hull side.

Suppose none does. Thus `5` is not on the hull side `0--6` of `F4`,
and neither `0` nor `8` lies on the hull side `1--3` of `F7`.
The corner of `F3` at `0` is at least pi. Shared-edge exclusion at
`0--3` makes the corner of `F7` at `0` strictly convex. Its complementary
notch `(1,8,0,3)` is therefore a simple quadrilateral reflex at `0`, so

\[
0\in\operatorname{int}\operatorname{conv}\{1,8,3\}.
\tag{10}
\]

Let `h` be a nonzero affine linear functional vanishing on the plane of
`F3`. In particular,

\[
h(0)=h(3)=h(4)=h(5)=0.
\]

The inclusions in the three quadrilateral hulls give

\[
h(6)=a h(1),\quad 0<a<1;
\qquad 0=b h(6)+c h(7),\quad b>0, c>0.
\tag{11}
\]

Here `c>0` uses the assumed absence of the first hull-side pair in
(9). Suppose first that `h(6)` is nonzero, and choose the sign of `h`
so that `h(6)<0`. Then

\[
h(1)<h(6)<0<h(7).
\]

Face `F6` expresses `1` as a convex combination of `6,7,8`, with
positive coefficients at `6,8`. If `h(8)>=0`, this would give
`h(1)>h(6)`, a contradiction. Thus `h(8)<0`. The triangle in (10)
meets the zero plane only at `3`, contradicting the distinct vertex `0`.

It follows that `h(6)=0`. Equations (11) give `h(1)=h(7)=0`, and the
`F6` inclusion then gives `h(8)=0`. The non-hull-side inclusion of `0`
in hull triangle `(3,2,1)` has positive coefficient at `2`, so `h(2)=0`.
All nine vertices lie in the zero plane, another contradiction.
This proves (9).

### 5.4. `V9E15_068`: the same sign contradiction without a notch

The nontriangular hulls are

\[
\begin{array}{c|c|c}
&\text{boundary}&\text{actual hull}\\\hline
F_3&(0,5,6,7)&(0,6,7)\\
F_4&(1,2,3,8)&(1,2,3)\\
F_5&(1,4,5,6)&(1,4,5)\\
F_6&(1,6,7,8)&(6,7,8)\\
F_7&(0,5,4,3,8)&(5,4,3).
\end{array}
\]

Let `h` vanish on the pentagon plane `(3,4,5)`. Then

\[
h(0)=h(3)=h(4)=h(5)=h(8)=0.
\]

The quadrilateral hull inclusions imply

\[
\begin{aligned}
h(6)&=a h(1),&0<a<1,\\
0&=b h(6)+c h(7),&b>0,\ c\ge0,\\
h(1)&=d h(6)+e h(7),&0<d<1,\ e\ge0.
\end{aligned}
\tag{12}
\]

If `h(6)` is nonzero, change the sign so it is negative. The first two
relations give `h(1)<h(6)<0<h(7)`, whereas the third gives
`h(1)>h(6)`. Hence `h(6)=h(1)=0`.

If vertex `5` of `F3` is not on the hull side `0--6`, then `c>0`
and `h(7)=0`. If vertex `8` of `F4` is not on the hull side `1--3`,
its positive coefficient at `2` gives `h(2)=0`. These two absences would
make every vertex coplanar. Therefore at least one of

\[
F_3:(5,7),\qquad F_4:(8,2)
\tag{13}
\]

is an additional weak support pair.

### 5.5. Explicit completion trails

Every single pair in (8), (9) and (13) individually completes an Euler
trail. The following hand-checkable table gives all eight cases.

| Map | Added pair `(face;u,v)` | Face order | Vertex walk |
|---|---|---|---|
| `033` | `(5;3,4)` | `0,6,1,7,4,5,2,3` | `0,6,0,7,8,3,4,5,2` |
| `033` | `(7;1,7)` | `0,6,4,1,7,2,3,5` | `0,6,0,8,7,1,4,2,1` |
| `033` | `(7;5,7)` | `0,6,4,1,7,2,5,3` | `0,6,0,8,7,5,1,2,4` |
| `057` | `(4;5,7)` | `0,6,4,3,2,1,5,7` | `0,8,7,5,3,2,4,1,2` |
| `057` | `(7;0,2)` | `0,6,4,7,1,5,2,3` | `0,7,6,0,2,1,4,3,4` |
| `057` | `(7;2,8)` | `0,4,6,7,1,5,2,3` | `0,7,6,8,2,1,4,3,4` |
| `068` | `(3;5,7)` | `0,6,3,5,1,2,7,4` | `0,8,7,5,1,2,4,3,1` |
| `068` | `(4;2,8)` | `0,3,6,4,1,5,2,7` | `0,7,6,8,2,1,4,3,4` |

## 6. Status of construction attempts

Direct contraction of the existing ten-vertex example does not yet
produce a smaller example. A bottom-triangle edge contraction loses a
face. Keeping the other coordinates fixed while contracting `C0--Y0`
makes an adjacent dark face self-intersect: the edges `C2--Y0` and
`X1--Y2` meet at the interior parameters `45/61` and `43/61`.

A different apparent nine-vertex union of two tetrahedra, obtained by
putting one apex in the other tetrahedron's face plane, fails the
topologically convex incidence condition. Two faces meet at an isolated
vertex and also along a disjoint edge; the graph has a two-vertex cut.
It is not one of the eight nine-vertex, fourteen-edge polyhedral maps.

These failed construction routes are not lower-bound proofs. The
geometric arguments in Sections 1--5 are the substantive contribution
to the minimum-count calculation.
