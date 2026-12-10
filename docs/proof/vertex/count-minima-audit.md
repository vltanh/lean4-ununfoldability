# Independent audit of the residual geometric proofs

## Result and scope

The geometric claim for `V9E14_004` is valid under the stated embedded
polyhedral-sphere assumptions. In fact, the stronger argument in Section
2A proves that this exact three-pentagon support configuration is
geometrically impossible, including its flat cases. The plane-rank case split in
`count-minima-residuals.md` survives the checks below. A shorter
proof using the three complementary quadrilaterals eliminates the entire
plane-rank case split and handles flat limiting cases explicitly. The
same lemma covers the corresponding `V9E15_010` and `V9E15_011` band
configurations. Sections 6--10 independently check the remaining geometric
arguments for `V9E15_033`, `057`, `068`, and `009`.

The six parameterized strip trails in that note also check: all twelve
expanded trails use every face exactly once and use only a certified
triangular-hull pair, the chosen quadrilateral diagonal, or the stated
additional weak pair. Turning those port trails into a vertex unfolding
uses the separate strip and noncrossing-Euler lemmas. This audit does not
replace the separate completeness checks for the incidence census or for
the polygon support models.

The convention here is that unfolding forbids intersection of face
interiors and permits boundary contacts. A weak pair means that a
positive-width closed slab contains the face, with the two named ports
on its two supporting boundary lines.

## 1. Configuration and precise claim

The faces, with their exact triangular convex hulls, are

\[
\begin{aligned}
P_4&=(0,4,2,3,8),&\operatorname{conv}(P_4)&=\triangle423,\\
P_5&=(0,4,5,6,7),&\operatorname{conv}(P_5)&=\triangle456,\\
P_6&=(1,3,8,7,6),&\operatorname{conv}(P_6)&=\triangle136.
\end{aligned}
\]

All three hull triangles are nondegenerate. The inner triangle is 078,
and its three vertices have degree three in the surface graph. Faces
are simple polygons, distinct original vertices have distinct positions,
and intersections of faces are exactly their prescribed common edge,
common vertex, or the empty set.

**Claim.** At least one of these six additional weak pairs exists:

\[
P_4:(2,0),(2,8);\qquad
P_5:(5,0),(5,7);\qquad
P_6:(1,7),(1,8).
\]

The claim imposes no condition on the hull type of the remaining
quadrilateral 1245.

## 2. A proof without plane-intersection casework

### 2.1. Boundary cases already supply the required weak pair

Consider P4. Its sides 42 and 23 are actual edges of the polygon.
Neither omitted vertex 0 nor 8 can lie in the relative interior of
either of these two segments: that would put a polygon vertex on a
nonincident edge, or make two boundary edges overlap, contrary to
simplicity. Neither can coincide with a hull vertex.

Consequently each of 0 and 8 is either strictly inside the hull triangle
423 or on the relative interior of the remaining hull side 34.
If v is on 34, a linear height above the line 34 is minimized at v
and maximized at 2. Thus (v,2) is a weak pair with positive width.
The identical observation for the other faces uses hull side 46 with
opposite tip 5, and hull side 36 with opposite tip 1.

Therefore, to prove the claim, assume for contradiction that all six
omitted-vertex occurrences are strictly inside their respective hull
triangles. This loses no flat or coincident-plane case: every excluded
boundary occurrence has already produced one of the desired pairs.

### 2.2. The complementary notch quadrilaterals are genuine simple polygons

The three complementary quadrilaterals are

\[
N_4=(4,0,8,3),\qquad
N_5=(4,0,7,6),\qquad
N_6=(3,8,7,6).
\]

For example, the boundary chain 4--0--8--3 is a simple arc because it is
part of the simple boundary of P4. Its interior points and all its open
segments lie strictly inside triangle 423. The closing segment 3--4
is on the hull boundary and intersects that arc only at its endpoints.
Thus N4 is a simple quadrilateral of positive area. The same argument
applies to N5 and N6. A straight angle at an inner vertex is not excluded
at this stage.

The chain divides the hull triangle into P4 and N4. At either inner
vertex, the two interior angles therefore sum to 2*pi:

\[
\theta_{P_i}(v)+\theta_{N_i}(v)=2\pi.
\tag{1}
\]

### 2.3. Cubic vertices force three strictly reflex notch corners

At a degree-three vertex, at most one incident face can have interior
angle at least pi. Indeed, two such faces share an incident edge. Each
contains, locally, the ray opposite that edge: in its interior for a
strictly reflex corner and on its boundary for a straight corner. Their
intersection would consequently extend beyond their prescribed common
edge, which is impossible. This argument includes equality at pi.

At vertex 0, apply this fact to P4 and P5. At least one of their angles
is strictly less than pi; by (1), the corresponding notch angle is
strictly greater than pi. Thus at least one of N4,N5 is strictly reflex
at 0. Similarly, at least one notch is strictly reflex at 7, and at
least one is strictly reflex at 8.

A simple quadrilateral has at most one strictly reflex corner. There
are three quadrilaterals and three distinct inner vertices requiring
such a corner. It follows that each notch has exactly one strictly
reflex corner, and each inner vertex is strictly reflex in exactly one
notch. In particular, no straight notch corner remains an unaccounted
limiting case.

### 2.4. Strict convex combinations force a common plane

The reflex vertex of a simple concave quadrilateral lies strictly inside
the triangle formed by the other three vertices. Hence, for every inner
vertex x in {0,7,8}, one obtains a relation

\[
x=\alpha_x a_x+\beta_x b_x+\gamma_x y_x,
\qquad
\alpha_x,\beta_x,\gamma_x>0,
\qquad
\alpha_x+\beta_x+\gamma_x=1,
\tag{2}
\]

where a_x,b_x belong to the outer set {3,4,6} and y_x is another inner
vertex. The outer pair is exactly the hull side of the corresponding
notch. These are ordinary convex combinations in three-dimensional
space, so no common-plane assumption has entered the argument.

Let l be any affine linear functional vanishing on the affine hull of
{3,4,6}. Equation (2) gives

\[
l(x)=\gamma_x l(y_x),\qquad 0<\gamma_x<1.
\]

If the maximum M of |l(x)| over the three inner vertices were positive,
choosing a vertex attaining it would give

\[
M=\gamma_x |l(y_x)|\le\gamma_x M<M,
\]

a contradiction. Thus every such functional vanishes on all three inner
vertices. They lie in the affine hull of {3,4,6}.

The inner triangle 078 is nondegenerate, so 3,4,6 cannot be collinear.
Write H for their plane. All six band vertices lie in H. Each notch has
positive area and lies both in H and in its pentagon's face plane;
therefore each pentagon's plane is H. This places the remaining tips
2,5,1 in H as well. All nine vertices, and hence all faces, are coplanar.
An embedded closed polyhedral sphere cannot be contained in a plane.
This final contradiction proves the claim.

The argument also shows exactly where an apparent flat exception must
occur: an omitted vertex lies on its missing hull side and supplies the
extra weak pair. It does not assume that a non-hull vertex is necessarily
reflex in its original face.

## 2A. Stronger conclusion: the exact configuration is impossible

The lower-bound audit suggested retaining the flat boundary cases in the
angle count itself. The following strengthening checks out and makes
even the additional-pair alternative unnecessary for this configuration.

Each triangular-hull pentagon has at least one interior angle at least
pi among its two omitted corners. Otherwise all five corners would be
strictly convex and all five vertices would be hull vertices. The
three hull vertices themselves always have strictly convex corners.

There are three pentagons, so there are at least three occurrences of
an omitted corner with angle at least pi. At each of the three cubic
inner vertices, at most one such occurrence is allowed by the local
intersection argument in Section 2.3. Hence there are exactly three:
one in each pentagon and one at each inner vertex.

The unique such corner in a pentagon cannot have angle exactly pi.
If it did, all corners would be at most pi, exactly one would be straight,
and the other four would be strictly convex. The polygon would be convex
with four hull vertices, contradicting its exact triangular hull.
Consequently each pentagon has one strictly reflex omitted corner y and
one strictly convex omitted corner x. At each inner vertex one of its
two pentagon occurrences is strictly convex.

We now check the only delicate planar implication, including its flat
boundary case. Write a,b for the missing hull-side endpoints of a
pentagon, with x,y its two omitted vertices. The strictly reflex corner
y must be strictly inside the hull triangle: no reflex angle can occur
on a supporting hull line. For the strictly convex corner x there are
two possibilities:

- If x is on the missing hull side, it is in the relative interior of
  segment ab, hence is a strict convex combination of a and b.
- If x is strictly inside the hull triangle, both omitted vertices are
  interior and the complementary quadrilateral is simple. Its angle at
  x is 2*pi minus the strictly convex original angle, so x is its reflex
  vertex. Thus x lies strictly inside triangle aby.

The other two hull sides cannot contain x, by simplicity and the fact
that they are actual polygon edges, as already checked in Section 2.1.
In both cases there is a relation

\[
x=\alpha a+\beta b+\gamma y,
\qquad \alpha,\beta>0,\quad\gamma\ge0,
\quad\alpha+\beta+\gamma=1,\quad\gamma<1.
\tag{3}
\]

Every inner vertex has one strictly convex pentagon occurrence, so (3)
holds for each of 0,7,8 with a,b in {3,4,6} and y another inner vertex.
The same absolute-value maximum argument used for (2) puts all inner
vertices in the affine hull of the three outer vertices. Since 078 is
a nondegenerate triangle, this affine hull is a plane H.

For each pentagon its strictly reflex omitted vertex y is off its missing
hull-side line ab. Thus its three band vertices a,b,y already span its
face plane. All three belong to H, so each pentagon plane is H even when
the other omitted vertex x lies on ab. Its remaining hull tip is in H
as well. Again all nine vertices are coplanar, impossible for an embedded
closed sphere.

This proves strict infeasibility of the exact configuration in Section 1.
No weak-port inference, generic-position assumption, or plane-rank split
is needed for this stronger exclusion. The weaker proof and strip
certificates remain valid, but are redundant once (3) is used.

## 3. Check of the original plane-rank argument

The shorter proof above makes the following case split unnecessary, but
the explicit checks are recorded because these were the potential gaps.

| Case | Audit finding |
|---|---|
| All three face planes coincide | All nine vertices lie in that plane; invalid as an embedded sphere. |
| Exactly two planes coincide | Their intersection with the third contains both of its missing-side endpoints and its two omitted vertices. Hull containment puts the omitted vertices on that hull side and supplies the stated weak pairs. |
| Three distinct planes share a line | All three inner vertices lie on the line, contradicting the nondegenerate inner triangle. |
| Three distinct planes have dependent normals and no common line | Their three pairwise intersection lines are distinct and parallel. In P4, a coordinate equal to 0 on line04 and 1 on line38 forces the hull tip2 simultaneously below0 and above1. The strict barycentric coefficients at the two bracketing hull endpoints justify both inequalities. |
| Three distinct planes meet at O=3,4,or6 | The other two inner vertices lie on the relevant missing hull sides. Hull containment bounds them to the segments, so the listed weak pairs follow. No generic-position assumption is needed. |
| Three distinct planes meet at another point O | Independent normals give three independent pairwise-intersection directions. Since the three outer vertices differ from O, the proposed affine normalization is legitimate. The hull-side coefficients force the six strict negative tip coordinates. Simplicity then forces at least two positive inner parameters, while cubic reflex exclusion permits at most one. |
| O equals an inner vertex, or a parameter is zero | The same simplicity test includes equality: two nonadjacent edges would meet at O if both parameters were nonpositive. The argument needs only strictly positive parameters for the final double-reflex contradiction. |

No counterexample to the original plane-rank argument was found. The
complementary-quadrilateral proof is preferable for presentation because
the strict convex-combination step subsumes every row of this table.

## 4. Independent check of the strip witnesses

Every simple quadrilateral 1245 has a supporting diagonal 14 or 25.
For each of the six possible additional weak pairs, the construction
note gives a trail for either diagonal choice. After substituting the
two allowed values of the parameter v in each row, this gives twelve
trails.

The independent check verified, for every expanded trail:

- its face order is a permutation of 0,1,2,3,4,5,6;
- its consecutive vertex pairs belong to the indicated faces;
- the quadrilateral uses exactly its chosen diagonal;
- the special pentagon uses the claimed additional weak pair;
- every other pair joins two vertices of the face's actual triangular
  hull.

All twelve checks passed. Some vertex labels occur more than once in
the vertex walk; those trails use the existing noncrossing-Euler
conversion, rather than the more restrictive distinct-hinge strip
criterion. This distinction should remain explicit in any final proof.

## 5. What this audit establishes

The exact residual support configuration of `V9E14_004` has no valid
embedded realization, by Section 2A. The weaker weak-pair conclusion and
its explicit full-face port trails also check independently. Both
arguments are uniform over the quadrilateral's hull type and over all
degeneracies of the three pentagon planes.

This completes the geometric audit of that residual. Deducing a numerical
minimum still requires the separately verified exhaustion of all maps
and support models, together with the weak-strip and noncrossing-Euler
unfolding lemmas.

## 6. Audit of `V9E15_033`

The nontriangular faces and exact hulls are

\[
\begin{array}{c|c|c}
\text{face}&\text{boundary}&\text{hull}\\\hline
4&(0,3,1,8)&(0,3,8)\\
5&(1,3,2,4)&(1,2,4)\\
6&(0,3,2,5,6)&(0,3,6)\\
7&(1,5,6,7,8)&(6,7,8).
\end{array}
\]

The omitted vertex 1 of quadrilateral 4 has angle at least pi.
Quadrilateral 4 and pentagon 7 share edge 18. Two incident faces cannot
both have angle at least pi at an endpoint of their shared edge, by the
opposite-edge-ray intersection argument. Thus pentagon 7 has a strictly
convex corner at 1. This argument uses the shared edge and does not
require vertex 1 to have degree three.

If either omitted vertex 1 or 5 lies on hull side 68 of face 7, it gives
the weak pair (1,7) or (5,7) in that face. Otherwise both are strictly
inside hull triangle 678. Its complementary quadrilateral (8,1,5,6)
is simple and reflex at 1, whence

\[
1\in\operatorname{int}\triangle856.
\tag{4}
\]

Face 6 also gives

\[
5\in\triangle036
\]

with strictly positive coefficient at 6: the bracketing endpoints of
the omitted-vertex chain are 3 and 6. Face 4 gives
1 in triangle 038. If 0,3,8,6 were affinely independent, the coordinate
belonging to 6 would vanish throughout triangle 038, but would be
positive throughout triangle 856 except at 8. The two inclusions would
force 1=8, contrary to distinct vertices. Thus 0,3,6,8 are coplanar.

Their plane H is well-defined because 036 is an actual nondegenerate
hull triangle. Face 6 places 2 and 5 in H; face 4 places 1 in H.
Every vertex except possibly 4 and 7 now lies in H.

If 4 is outside H, intersect the plane of hull triangle 124 with H.
The intersection is line 12. The omitted vertex 3 belongs to both H
and triangle 124, so it is on segment 12 and gives the weak pair (3,4)
in face 5. If 4 is in H, vertex 7 must be outside H, since all vertices
cannot be coplanar. Intersecting triangle 678 with H then puts 1 and 5
on its side 68, giving the previous face-7 weak pairs.

Therefore at least one of

\[
\text{face7: }(1,7),(5,7),\qquad
\text{face5: }(3,4)
\]

is available. Strict coefficient and flat-quad boundary cases all check.

## 7. Audit of `V9E15_057`

The relevant exact hull data are

\[
\begin{array}{c|c|c}
3&(0,3,4,5)&(3,4,5)\\
4&(0,5,6,7)&(0,6,7)\\
5&(1,4,5,6)&(1,4,5)\\
6&(1,6,7,8)&(6,7,8)\\
7&(0,3,2,1,8)&(3,2,1).
\end{array}
\]

Quadrilateral 3 has angle at least pi at its omitted vertex 0. Its
shared edge 03 with pentagon 7 therefore forces the latter's angle at
0 to be strictly convex. If either omitted vertex 0 or 8 lies on the
missing hull side 13, face 7 supplies (0,2) or (8,2). Otherwise both are
strictly interior, and the complementary quadrilateral (1,8,0,3)
is reflex at 0. Hence

\[
0\in\operatorname{int}\triangle183.
\tag{5}
\]

Let h_i be signed height above the plane H of face 3. Then
h_0=h_3=h_4=h_5=0. The bracketing-endpoint coefficients in the three
other quadrilaterals give

\[
h_6=a h_1,\quad 0<a<1,
\tag{6}
\]

\[
0=b h_6+c h_7,\quad b>0,\quad c\ge0,
\tag{7}
\]

\[
h_1=d h_6+e h_7+f h_8,
\quad d,f>0,\quad e\ge0,\quad d+e+f=1.
\tag{8}
\]

If c=0 in (7), the omitted vertex 5 of face 4 is on side 06 and
supplies the weak pair (5,7). Assume c>0.

If h_6 is nonzero, reverse the sign of height so that h_6<0.
Equation (6) gives h_1<h_6<0 and (7) gives h_7>0. If h_8 were
nonnegative, the convex combination (8) would be strictly greater than
h_6, contradicting h_1<h_6. Thus h_8<0. But (5), with its strictly
positive coefficients at 1 and 8 and with h_3=0, gives h_0<0, again
a contradiction.

Thus h_6=0. Equation (6) gives h_1=0, (7) gives h_7=0, and (8) gives
h_8=0. Since omitted vertex 0 is strictly inside hull triangle 321
under the current assumption, its coefficient at 2 is positive. Its
zero height, together with h_3=h_1=0, forces h_2=0. All nine vertices
would belong to H, which is impossible.

Consequently one of face 4's pair (5,7) or face 7's pairs (0,2),(8,2)
must be available. The inequalities a<1 and f>0 remain strict even when
the other quadrilateral omissions are flat, because the two bracketing
hull endpoints have strictly positive coefficients. No omitted flat
case was found.

## 8. Audit of `V9E15_068`

The relevant faces are

\[
\begin{array}{c|c|c}
3&(0,5,6,7)&(0,6,7)\\
4&(1,2,3,8)&(1,2,3)\\
5&(1,4,5,6)&(1,4,5)\\
6&(1,6,7,8)&(6,7,8)\\
7&(0,5,4,3,8)&(5,4,3).
\end{array}
\]

Take signed height h above the plane of face 7, so
h_0=h_3=h_4=h_5=h_8=0. The hull inclusions in faces 5,3,6 yield

\[
h_6=a h_1,\quad0<a<1,
\qquad
0=b h_6+c h_7,\quad b>0,\ c\ge0,
\tag{9}
\]

\[
h_1=d h_6+e h_7,\quad0<d<1,\quad e\ge0.
\tag{10}
\]

Here d<1 follows from the strictly positive coefficient of the other
bracketing hull endpoint 8 in face 6, even though its height is zero.

If h_6 is nonzero, orient height so that h_6<0. The first equation
gives h_1<h_6. The second requires c>0 and h_7>0. But (10) then gives
h_1>h_6, a contradiction. Thus h_6=h_1=0.

If c=0, vertex 5 is on hull side 06 in face 3, supplying the weak pair
(5,7). Otherwise (9) forces h_7=0. In face 4, omitted vertex 8 has
positive coefficients at its bracketing endpoints 1 and 3 and a
nonnegative coefficient at 2. If that last coefficient is zero, it
supplies weak pair (8,2). Otherwise its zero height forces h_2=0.
Without either weak pair, all nine heights vanish, which is impossible.

Thus face 3's pair (5,7) or face 4's pair (8,2) is always available.
All plane coincidences and coefficient-zero limits are explicitly
included in this argument.

## 9. Independently reconstructed trails for the three fifteen-edge cases

The following table was reconstructed directly from the exact hull pairs
and the additional pair. The face order is a permutation of all eight
faces; consecutive entries in the vertex walk are the ports used by
those faces. Each row was also checked against the recorded model.

| Map | Extra pair | Face order | Vertex walk |
|---|---|---|---|
| 033 | face7: (1,7) | 0,6,4,1,7,2,3,5 | 0,6,0,8,7,1,4,2,1 |
| 033 | face7: (5,7) | 0,6,4,1,7,2,5,3 | 0,6,0,8,7,5,1,2,4 |
| 033 | face5: (3,4) | 0,6,1,7,4,5,2,3 | 0,6,0,7,8,3,4,5,2 |
| 057 | face4: (5,7) | 0,6,4,3,2,1,5,7 | 0,8,7,5,3,2,4,1,2 |
| 057 | face7: (0,2) | 0,6,4,7,1,5,2,3 | 0,7,6,0,2,1,4,3,4 |
| 057 | face7: (8,2) | 0,4,6,7,1,5,2,3 | 0,7,6,8,2,1,4,3,4 |
| 068 | face3: (5,7) | 0,6,3,5,1,2,7,4 | 0,8,7,5,1,2,4,3,1 |
| 068 | face4: (8,2) | 0,3,6,4,1,5,2,7 | 0,7,6,8,2,1,4,3,4 |

The same data are in `data/vertex/minima/minima_graph_audit_e15_trails.json`.
As with the seven-face trails, repeated vertex labels require the
noncrossing-Euler conversion, which is a separate lemma.

## 10. Audit of `V9E15_009`

The three pentagons in the lower-bound note have hulls

\[
P_5=(0,3,2,1,8),\quad H_5=\triangle321;
\qquad
P_6=(0,3,4,5,6),\quad H_6=\triangle345;
\qquad
P_7=(1,5,6,7,8),\quad H_7=\triangle678.
\]

If any omitted vertex is on its missing hull side, the claimed extra
weak pair follows directly. Assume all six omitted-vertex occurrences
are strictly interior to their hull triangles.

If all three face planes coincide, all nine vertices are coplanar. If
exactly two coincide, the intersection with the third contains its two
missing-side hull endpoints and both omitted vertices. For the three
possible coincidences the third-plane hull sides are respectively 68,
35, and 13. Strictly interior omitted vertices cannot lie on those lines.
Thus the planes are distinct.

The shared-edge lines are 03, 18, and 56. In each hull triangle, the two
relevant lines are proper cevians from different hull vertices through
strictly interior points. Extending each to the opposite hull side gives
segments with alternating boundary endpoints, so they intersect strictly
inside the triangle. In P5, the intersection of lines 03 and 18 belongs
to all three planes; call it T. It is also on line 56. The analogous
cevian argument in P6 and P7 shows that T is strictly inside both their
hull triangles as well. Parallel lines, a common triple-intersection
line, and a point at a hull vertex are thereby excluded without an
unstated generic-position assumption.

Vertex 1 is extreme in H5, and 8,T are inside H5 on line18. Hence T
lies on the open ray from 1 through 8. Vertex 8 is extreme in H7, and
1,T are inside H7 on the same line, giving the opposite open ray. Since
T is neither hull vertex, it lies in the open segment18. The same argument
using the extreme vertices 5 in H6 and 6 in H7 puts T in open segment56.
Segments18 and56 are nonincident boundary edges of P7. Their intersection
contradicts simplicity.

The six hull-side weak-pair alternatives therefore exhaust all valid
realizations of this support model. All six printed completion trails
in `count-minima-lower-tables.md`, Section 8.4, were independently checked
against the exact face-model pairs and passed.

## 11. Master-proof consistency check

The master note `count-minima.md` was checked for the links between
the numerical reduction, incidence exhaustion, conservative support
models, actual-hull refinement, residual geometry, and unfolding lemma.
No remaining mathematical gap was identified in the audited chain.

Three wording details were tightened during this check:

- The support functional is explicitly nonconstant, ensuring that a weak
  pair has positive width.
- The rotating-support argument states that a fixed unordered strict
  pair occupies one interval of directions modulo pi, justifying the
  asserted number of distinct pairs.
- The bulk model counts include the two incidence types with heptagonal
  faces, which require 70 conservative models per heptagon. Only the
  subsequent residual refinement is limited to hull sizes at most six.

The independent finite-certificate checkers and the separate residual
checker provide the finite coverage statements. This audit supplies the
geometric checks above; neither numerical coordinate sampling nor an
assumption of generic spatial position is used in them.
