# Four small families as constrained stacked spheres

This note gives an exact reduction, not a new universal unfolding
theorem. The incidence families CF004, CF006, CF007, and CF009 all admit
the same eight-triangle refinement. An unfolding of the refinement
solves the original problem precisely when the inserted diagonals remain
uncut. A geometric union of three tetrahedra is an additional statement:
it holds for CF004, and for a facewise isometric representative of the
nonflat CF007 case, but is not automatic for CF006 or CF009.

## 1. The common triangular template

For six distinct vertices write the labels as

\[
(A,B;P_0,P_1,P_2,P_3).
\]

The eight boundary triangles are

\[
ABP_0,\quad AP_0P_1,\quad BP_0P_1,\quad
AP_1P_2,\quad BP_1P_2,\quad
AP_2P_3,\quad BP_2P_3,\quad ABP_3.                 \tag{1}
\]

Combinatorially this is the boundary of the abstract ball obtained by
gluing the three tetrahedra

\[
T_0=ABP_0P_1,\qquad T_1=ABP_1P_2,\qquad
T_2=ABP_2P_3                                      \tag{2}
\]

along `ABP1` and `ABP2`. The vertices `A,B` are adjacent to all other
vertices; deleting them leaves the path `P0-P1-P2-P3`. Equivalently,
start with `T1` and stack a tetrahedron on each of its adjacent faces
`ABP1,ABP2`. This is the six-vertex stacked triangular sphere CF009.

The following table uses the census vertex labels. Each listed diagonal
splits one original quadrilateral; all remaining original faces are
already triangles.

| Original family | `(A,B)` | `(P0,P1,P2,P3)` | Inserted diagonals, which must remain uncut |
|---|---|---|---|
| CF004 | `(4,5)` | `(1,0,2,3)` | `05 = BP1`, `24 = AP2` |
| CF006 | `(2,3)` | `(0,4,5,1)` | `23 = AB` |
| CF007 | `(4,5)` | `(0,3,2,1)` | `24 = AP2` |
| CF009 | `(4,5)` | `(0,2,3,1)` | none |

For example, the CF004 quadrilaterals `0152` and `0234` become
`015,025` and `024,234`, respectively. The CF006 quadrilateral `0213`
becomes `023,123`; here the prescribed uncut diagonal is the universal
edge itself. For CF007, use `(X,P,Q,C,A,B)=(0,1,2,3,4,5)`:
the diagonal is `AQ`, and the outer path is `X-C-Q-P`.

These are direct face-incidence identities. In a geometric realization,
a listed diagonal is a valid triangulation only when both resulting
triangles have positive area. Strictly convex quadrilaterals meet this
condition. Degenerate choices at flat corners require separate treatment,
described below; they are not positive-area triangular refinements.

## 2. Exactly what retaining the diagonals accomplishes

**Proposition (intact-face equivalence).** Suppose each inserted
diagonal gives two positive-area triangles. The original surface has a
nonoverlapping edge unfolding if and only if its triangular refinement
has one in which every inserted diagonal remains a retained hinge.

**Proof.** Refining each original face in an existing unfolding leaves
its planar polygon unchanged. Retain each new diagonal. Replacing a
vertex of the original retained dual tree by the two triangle vertices
and their diagonal edge again gives a tree.

If a proposed layout starts with additional retained hinges, a dual
spanning tree may be chosen while preserving all inserted diagonals:
these disjoint within-face diagonal edges form a forest, and any forest
in a connected graph extends to a spanning tree. No face placement changes.

Conversely, a retained diagonal identifies its two incident triangles
along their full common edge. Coherent development puts them on opposite
sides of that line. Since their spatial union was a convex coplanar
quadrilateral, their planar union is exactly an isometric copy of that
original face. Contract each inserted diagonal in the retained dual
tree. This produces a retained dual tree for the original faces.

The original face interiors cannot overlap: a nonempty intersection of
two such interiors would contain a point off all the finitely many
inserted diagonal lines, giving an intersection of two refined triangle
interiors. Thus merging the triangles preserves nonoverlap. QED.

Consequently an unrestricted unfolding theorem for CF009 would not by
itself settle the other three rows. It must also respect the indicated
hinges under their coplanarity and convexity constraints.

## 3. When the abstract tetrahedra form the actual solid

Write

\[
[U,V,W,Z]=\det(V-U,W-U,Z-U),\qquad
\delta_i=[A,B,P_i,P_{i+1}].                         \tag{3}
\]

Assume all three tetrahedra are nondegenerate and the eight triangles
in (1) form an embedded sphere. An end tetrahedron attaches outward to
`T1` exactly when its opposite vertex is across the shared face from
the remaining core vertex. In the determinant notation the two
conditions are

\[
\delta_0\delta_1>0,\qquad \delta_2\delta_1>0.       \tag{4}
\]

**Proposition (outward-union criterion).** Under these assumptions,
(4) implies that the three tetrahedra have pairwise disjoint interiors,
their union is the bounded solid of the embedded sphere, and their
intersections are precisely the two prescribed triangular interfaces
and the common edge `AB` for the two end tetrahedra.

**Proof.** Reverse all orientations if necessary so that the three
determinants are positive. Orient each geometric tetrahedron outward.
The induced orientations on the shared triangles are opposite, so the
sum of their oriented boundaries cancels those two triangles and is
exactly the oriented eight-triangle sphere.

Here is the elementary crossing-count consequence of that identity.
For a point off all triangle planes, take a ray to infinity transverse
to every triangle and avoiding every edge. The signed number of
crossings of the sphere is the sum of the three corresponding crossing
numbers for the tetrahedra. Each tetrahedron contributes `1` precisely
at its interior points and `0` outside. An embedded oriented sphere
has crossing number `0` outside its bounded component and either `1`
or `-1` throughout that component. The sum is nonnegative and positive
somewhere; therefore its nonzero value is `1`. No point belongs to two
tetrahedron interiors, and the bounded component is their union up to
its boundary. Taking closures gives equality of the closed solids.

Adjacent tetrahedra lie on opposite sides of their shared plane, so
their intersection is exactly the indicated triangular face. For the
end tetrahedra, any extra common point would lie on both boundaries.
If it were in the relative interior of an internal triangular face,
the adjacent pair of nondegenerate tetrahedra would fill a neighborhood
of it; the other end tetrahedron would then cause interior overlap.
Otherwise the point lies on an exterior triangle of each end
tetrahedron. Embeddedness of the boundary complex permits these two
groups of triangles to meet only on `AB`. Thus the end intersection is
exactly `AB`. QED.

The use of embeddedness is essential. Merely attaching two abstract
ears on outward sides does not, for arbitrary coordinates, rule out
intersections between the ears.

**Corollary (interior visibility kernel).** Such an outward union is
star-shaped about an interior point, not merely about points on its
common boundary edge.

**Proof.** Choose `q` in the relative interior of `AB`. For every
boundary triangle other than `ABP0,ABP3`, one endpoint of `AB` belongs
to the triangle and the other endpoint is strictly on its inward side.
Thus `q` is strictly inside its inward half-space. For the two end
triangles, `q` lies on the boundary planes.

Let `n0,n3` be unit inward normals to these end planes. They cannot
satisfy `n3=-n0`. The orientation at the two ends of the tetrahedral
chain would then put `P0,P3` on the same side of `AB` in the same
plane, making the two boundary triangles overlap in a neighborhood of
`q`. This contradicts embeddedness. Therefore the vector `w=n0+n3`
has positive dot product with both normals. For sufficiently small
positive `epsilon`, the point `x=q+epsilon*w` satisfies all boundary
face inward inequalities strictly: the two end inequalities become
strict, and the finitely many already strict inequalities persist.

For completeness, any point satisfying these strict inequalities is an
interior visibility point. Start a segment at a generic interior point
`y` of the solid and direct it toward `x`. If it first exited the solid
through the relative interior of a boundary face, its signed inward
distance from that face's plane would change from positive to negative.
Being affine along the segment, it could not then be positive at `x`.
This contradicts the corresponding strict inequality. Generic choices
avoid all boundary edges and vertices; limits and closedness extend
the conclusion to every `y` in the solid. In particular `x` belongs
to the solid and, lying on no boundary plane, is interior. Every such
segment stays inside. QED.

Equivalently, the angular sectors of the tetrahedra around `AB`
form one interval of total span less than `2*pi`. Disjoint interiors
exclude winding beyond one turn, and equality would make the end
boundary triangles overlap. The normal argument also works for a
longer nondegenerate outward tetrahedral chain around a common boundary
edge, subject to the same embedded-boundary condition.

## 4. CF004: convex quadrilaterals force outward attachment

First suppose the two quadrilaterals `0152` and `0234` are strictly
convex. Their planes are distinct: otherwise all six vertices would
be coplanar, which cannot realize an embedded sphere. They intersect
in the line `02`; vertices `5` and `4` are off that line in the two
respective planes. Thus the core tetrahedron `0245` is nondegenerate.

The intersecting diagonals of `0152` give an affine relation

\[
1=a\,0+b\,5-c\,2,\qquad
a,b,c>0,\qquad a+b-c=1.                            \tag{5}
\]

Indeed, express their intersection both as a strict convex combination
of `0,5` and as a strict convex combination of `1,2`, then solve for
`1`. Similarly, the diagonals of `0234` give

\[
3=d\,2+e\,4-f\,0,\qquad
d,e,f>0,\qquad d+e-f=1.                            \tag{6}
\]

Equation (5) puts `1` strictly across the plane `045` from `2`.
Equation (6) puts `3` strictly across `245` from `0`. Therefore

\[
\operatorname{conv}\{0,1,4,5\},\quad
\operatorname{conv}\{0,2,4,5\},\quad
\operatorname{conv}\{2,3,4,5\}                      \tag{7}
\]

satisfy (4). The preceding proposition proves that they form the
actual solid with disjoint interiors. In particular CF004 is an
outward three-tetrahedron union, with the two original quadrilaterals
obtained by the prescribed coplanar mergers.

The corollary supplies an interior visibility point for this solid.

### Flat quadrilateral corners

The same proof works whenever both chosen diagonals produce
positive-area triangles. The coefficients `a,b,d,e` in (5)-(6) may
then be zero, but `c,f` remain positive, which is all the outward-side
argument needs. The four cases in which these particular diagonals
degenerate have a simpler geometric description:

| Flat corner | Forced coplanar merger | Resulting surface |
|---|---|---|
| `1` in `0152` | `014` and `145` tile `045` | convex pyramid with base `0234` and apex `5` |
| `3` in `0234` | `235` and `345` tile `245` | convex pyramid with base `0152` and apex `4` |
| `2` in `0152` | `0234,235,345` tile `045` | tetrahedron `0145` |
| `0` in `0234` | `0152,014,145` tile `245` | tetrahedron `2345` |

For the first row, `1` lies strictly between `0` and `5`, so the two
triangles sharing `14` partition `045`; the other three triangular
sides and the convex base are exactly those of the indicated pyramid.
The second row is symmetric. For the third row, `2` lies between `0`
and `5`. The three indicated faces are coplanar and form an embedded
disk with boundary `0-2-5-4-0`, namely the boundary of triangle `045`
with a subdivided side. The planar Jordan theorem identifies their
union with that filled triangle. The fourth row is symmetric.

These descriptions include simultaneous flat corners. The indicated
apex is off the base plane, since otherwise the entire surface would
be coplanar. Thus these exceptional cases already unfold by the
[five-face theorem](five-face-convex-lower-bound.md). Lift a net of
the merged surface by retaining the original face subdivisions at
their existing positions. If they introduce dual cycles, restrict the
retained graph to a spanning tree without moving any polygon. All
cuts still use original whole edges or their original edge subdivisions;
no original face is cut through its interior.

The flattened exceptional solids are convex, so they also have interior
visibility points. Hence every embedded CF004 realization in this
convex-face model is star-shaped about an interior point. This geometric
conclusion alone is not an edge-unfolding theorem.

## 5. CF007: an isometric outward representative

The [CF007 reduction](cf007-global-unfolding.md) supplies the needed
geometric statement. In its notation the convex pyramid
`K = conv{P,Q,C,A,B}` splits along `AQ` into the two tetrahedra
`ABCQ` and `ABQP`. If necessary, reflect the remaining cubic vertex
`X` across the plane `ABC` so that it is on the opposite side from
`K`. This preserves every intact face polygon and every successful
retained-hinge pattern. The tetrahedron `XABC` then meets `K` exactly
in triangle `ABC`, giving an outward union with the table's outer path
`X-C-Q-P`.

The cited note treats flat caps separately. If a flat corner of the
quadrilateral makes `AQ` degenerate, the other diagonal `PC` gives a
positive-area refinement; its universal edge is then `BC` and its outer
path is `X-A-P-Q`. That diagonal must remain uncut instead.

## 6. CF006 and CF009: an outward union is not automatic

The distinction is visible in an exact CF006 realization. Take

\[
\begin{aligned}
0&=(-1,0,0),&1&=(1,0,0),&2&=(0,1,0),\\
3&=(0,-1,0),&4&=(10,0,1),&5&=(10,0,-1).
\end{aligned}
\]

Its original faces are

\[
0213,\quad024,\quad125,\quad245,\quad034,\quad135,\quad345.
\]

All faces are strictly convex. To verify embeddedness without a
numerical intersection test, start with tetrahedron `2345` and attach
tetrahedron `0234` outward along `234`. The point `1` is strictly
inside `2345`, since

\[
1=\frac9{20}\,2+\frac9{20}\,3
  +\frac1{20}\,4+\frac1{20}\,5.
\]

Replace its boundary face `235` by the three triangular faces of the
inward dent with apex `1`. Their interiors lie inside `2345` and meet
its other boundary faces only along the specified boundary edges, so
the resulting sphere is embedded. The triangles `023` and `123`
are coplanar, have disjoint interiors, and merge into the strictly
convex diamond `0213`.

In the table's order the three determinants are

\[
\delta_0=-2,\qquad\delta_1=-40,\qquad\delta_2=2.
\]

Thus the final tetrahedron is inward, rather than an outward member
of a disjoint union. Keeping the diagonal `23` separates the diamond
into triangles and gives an embedded CF009 realization with the same
feature. The combinatorial refinement alone therefore proves neither
geometric tetrahedralization nor the hypotheses of an outward-union
unfolding theorem.

For CF006, if the diagonal `23` degenerates because corner `0` or `1`
of the original quadrilateral is flat, the adjacent two triangles
merge and the surface reduces to a five-vertex triangular bipyramid
with flat subdivisions. The
[triangular-bipyramid theorem](triangular-bipyramid-unfolding.md)
settles those cases, with the same subdivision lifting argument as
above. This does not settle the nondegenerate cases in the table.

## 7. The remaining statement

The reduction concentrates four incidence families into one precise
problem: find a nonoverlapping development of (1), with the designated
hinges retained, for the face metrics supplied by the corresponding
row. For CF004 these metrics come from an outward union satisfying
two coplanar-merger constraints. For CF007 they have an outward
representative satisfying one such constraint. CF006 and unrestricted
CF009 also admit inward tetrahedra.

No universal development satisfying these conditions is proved here.
The available local-sector theorem does not separate remote face pairs,
and an arbitrary successful net of the triangular refinement need not
retain the diagonals required by an original quadrilateral.
