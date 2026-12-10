# CF008: every realization with nonnegative vertex curvature unfolds

## Theorem and scope

Let an embedded polyhedral sphere have the octahedral incidence CF008,
with eight positive-area triangular faces. Suppose every original
vertex has nonnegative intrinsic curvature

\[
 \kappa(v)=2\pi-\sum_{f\ni v}\angle_f(v)\ge0.
\]

**Theorem.** The surface has a nonoverlapping original-edge unfolding.
More specifically, choose a vertex \(B\) of maximum curvature and let
\(A\) be its unique nonneighbor. One of the four cut sets

\[
 \boxed{\{Aw:w\ne A,B\}\ \cup\ \{Bu\}},\qquad u\ne A,B,       \tag{1}
\]

gives an unfolding. Thus the 24 near-star cut trees obtained by varying
\(A\) and \(u\) cover every realization in the stated class.

The spatial solid need not be convex. No congruence, parallel-plane,
rotational-symmetry, or positive lower bound on individual curvatures
is assumed. Marked zero-curvature vertices and coplanar adjacent
triangles are allowed; boundary contacts in the net are allowed.

This closes the entire nonnegative-curvature stratum of CF008. It does
not prove universal CF008 unfoldability: realizations with one or more
negative-curvature vertices remain outside the theorem. Consequently it
does not settle the six-vertex minimum or close an entire census family.

The proof imports the established intrinsic star-unfolding theorem and
its global empty-angular-region property. It does not import a theorem
asserting that nonconvex six-vertex polyhedra unfold.

## 1. The precise star-unfolding facts used

A Euclidean polyhedral metric on a sphere whose cone angles are all at
most \(2\pi\) is isometric to a convex polyhedral surface, possibly a
doubly covered convex polygon, by Alexandrov's realization theorem.
Only the intrinsic metric is identified: the original triangles and
edges need not coincide with the facets and edges of that convex
realization.

The following established facts are applied to that metric.

1. Cutting one shortest path from a source \(x\) to each positive-
   curvature vertex gives a nonoverlapping star unfolding.
2. If the cut to a positive-curvature vertex \(v\) produces source
   copies \(x_-,x_+\), the **entire** star unfolding avoids the open
   exterior angular region at \(v\) between the rays \(vx_-\) and
   \(vx_+\). Its aperture is \(\kappa(v)\). Equivalently, the whole
   unfolding is contained in the complementary closed angular region
   of aperture \(2\pi-\kappa(v)\).

Fact 1 is Aronov--O'Rourke [1]. Fact 2 is Lemma 7, p. 45, of the
published Itoh--O'Rourke--Vilcu paper [2]. The discussion immediately
before that lemma allows choosing one shortest path in case of ties.
Its source \(x\) may be a vertex: the same paper explicitly uses this
case in its doubled-surface construction on pp. 47--48. The older
arXiv version numbers the angular-region statement Lemma 6; the
published numbering is used here.

These statements concern the whole planar image, so they can exclude
remote face intersections. A merely local empty sector would not
suffice for the argument below.

Zero-curvature marked points cause no extra geometric assumption.
First perform the star cuts to positive-curvature points, then add any
required shortest-path slits to the marked flat points. In the uses
below these extra paths are the original straight spokes from \(A\),
which are unique shortest paths and do not cross the other selected
paths. They add zero-width slits without moving any planar region.
Thus nonoverlap and the empty angular region at \(B\) are unchanged.
If one such slit is already part of another selected path, it is simply
already cut. The same intrinsic statements include the flat convex
carrier allowed by Alexandrov's theorem; degenerate doubly covered
polygons are explicitly included in [1], Section 6 and Appendix 1.

Each original triangular face, or each portion of one cut by a shortest
path, is an intrinsic Euclidean polygon. Its flat development is a
rigid planar copy. Thus an intrinsic star unfolding can be used here
without assuming that Alexandrov's convex carrier preserves the
original face incidence.

## 2. A shortest path between opposite vertices crosses one edge

Let \(A,B\) be any opposite vertices. Their four common neighbors form
an equatorial four-cycle \(C\). The four triangular faces at \(A\)
and the four at \(B\) form two disks with common boundary \(C\).

**Lemma.** In the original spatial coordinates,

\[
 d_S(A,B)=\min_{z\in C}\bigl(|A-z|+|B-z|\bigr).                 \tag{2}
\]

**Proof.** Every surface path from \(A\) to \(B\) meets \(C\).
At any meeting point \(z\), the lengths of its two subpaths are at
least their Euclidean endpoint distances \(|A-z|\) and \(|B-z|\).
Conversely, if \(z\) lies on an equatorial edge \(uv\), then the
segments \(Az\) and \(zB\) lie in the original triangles \(Auv\)
and \(Buv\). They are a surface path of exactly the displayed length.
The continuous function on the compact cycle attains its minimum.
This proves (2). QED.

Every original spoke \(Aw\) is also a globally shortest path: its
length equals the Euclidean distance of its endpoints, which no surface
path can undercut. It is unique as a path, since equality in that
Euclidean lower bound forces the straight segment.

Choose a minimizing point \(z\) in (2). There are two cases.

**Endpoint case.** If \(z=u\) is an equatorial vertex, then
\(Au\cup uB\) is a shortest path to \(B\). The star cuts from \(A\)
are already the four original spokes plus \(Bu\), so Fact 1 directly
proves (1). If the path passes through \(u\), then \(u\) must be a
flat marked point: a shortest path cannot pass through a positive-
curvature cone point. The zero-width-slit convention in Section 1
covers this case.

**Interior case.** Suppose \(z\) is in the relative interior of
\(uv\). Developing \(Auv\) and \(Buv\) to opposite sides of
\(uv\), the two segments of the shortest path form one straight
segment \(A-z-B\), with \(z\) strictly between its endpoints.
Indeed the interior of an edge is intrinsically flat, and a shortest
path there is straight in its planar development.

Thus only one original edge is crossed in the interior case, and only
two original faces are split by the additional star cut.

## 3. The maximum-curvature vertex supplies enough room

The eight triangles have total angle \(8\pi\), so summing the six
vertex deficits gives

\[
                    \sum_v\kappa(v)=12\pi-8\pi=4\pi.
\]

Choose \(B\) of maximum curvature. Then

\[
                   \kappa(B)\ge\frac{2\pi}{3}.                  \tag{3}
\]

Let \(A\) be its opposite vertex and take the star unfolding from
\(A\) using its four original spokes and a minimizing path from
Section 2. The endpoint case is already finished, so assume the
interior case with crossed edge \(uv\).

Cutting \(Az\cup zB\) produces two copies of this segment. At one
side of the slit, the two small pieces \(Azu\) and \(Bzu\), joined
along \(zu\), form one ordinary planar triangle \(ABu\). At the
other side, the pieces \(Azv\) and \(Bzv\) form a triangle \(ABv\).
This uses the straightness of \(A-z-B\): each union is a triangle,
not a bent or nonconvex polygon.

Let their angles at \(B\) be \(\alpha\) and \(\beta\).
They divide the angle at \(B\) in the original face \(Buv\), so

\[
              \alpha+\beta=\angle uBv<\pi.
\]

Consequently

\[
       \min(\alpha,\beta)<\frac\pi2<\frac{2\pi}3\le\kappa(B).
                                                               \tag{4}
\]

The smaller end triangle fits strictly within the empty angular region
at \(B\). This is the only angular estimate needed for the surgery.

## 4. Move the smaller end triangle and restore the intact faces

Suppose \(\alpha\le\beta\); the other case is symmetric. Write
\(A_-,A_+\) for the two source copies on the two sides of the
\(AB\) slit, and put

\[
                    \Theta_B=2\pi-\kappa(B).
\]

Orient the plane so that the whole star unfolding is in the closed
angular region \([0,\Theta_B]\) at \(B\), with rays \(BA_-\)
and \(BA_+\) at angles zero and \(\Theta_B\), respectively.
Choose the orientation so that the smaller end triangle
\(T=BA_-u\) occupies the angular interval \([0,\alpha]\).

The triangle \(T\) is attached to the rest only along \(Bu\):
its side \(A_-u\) was cut as one of the original spokes, its side
\(BA_-\) is the star slit, and \(zu\) is internal to \(T\).
Detach it along \(Bu\), and replace its position by the rotation
about \(B\) through angle \(\Theta_B\). This takes \(A_-\) to
\(A_+\), since both copies are at distance \(d_S(A,B)\) from \(B\),
and takes the first copy of \(z\) to the second copy.

The moved triangle occupies the angular interval

\[
                    [\Theta_B,\Theta_B+\alpha]
                    \subset [\Theta_B,2\pi].
\]

Its interior lies in the open empty angular region, by (4). It
therefore has no interior intersection with **any** stationary part of
the star unfolding. The stationary parts remain nonoverlapping by
Fact 1. No claim about a continuous collision-free rotation in space
is required; this constructs the final planar net.

Now identify the two copies of \(Az\) and of \(Bz\). On \(Az\),
the moved piece \(Azu\) joins the stationary piece \(Azv\) on the
opposite side, restoring exactly the original triangle \(Auv\).
On \(Bz\), the pieces \(Bzu\) and \(Bzv\) similarly restore
\(Buv\). Their two portions of \(uv\) are collinear and have the
original lengths \(|uz|\) and \(|zv|\), so the full original hinge
\(uv\) is retained. Every other original face is unchanged.

There are no residual cuts through face interiors. The final cuts are
exactly the four original \(A\)-spokes and \(Bu\), as in (1).
They form a spanning tree on the six original vertices: the spokes
connect \(A\) to all four equatorial vertices, and \(Bu\) attaches
\(B\) as the final leaf. Its dual complement is consequently a
spanning tree on the eight original faces.

The merged original faces retain pairwise disjoint interiors. Any
positive-area overlap after merging would contain a point away from
the finitely many temporary seam lines, and would therefore have
already been an overlap of two developed pieces, which has been
excluded. This completes the proof. QED.

## 5. Consequences and limits

The result uses all-six-vertex nonnegative curvature only to apply the
intrinsic star-unfolding theorem. It does not infer geometric convexity
of the given spatial realization. The largest-curvature choice then
converts a general star unfolding, whose last cut might cross two
faces, to one of 24 original-edge trees.

For CF008 the unique opposite pairs in the census labels are
`(0,5)`, `(1,4)`, and `(2,3)`. For example, if \(B=5\), then
\(A=0\), the four fixed cuts are `01,02,03,04`, and one of
`15,25,35,45` completes a successful cut tree.

An arbitrary nonconvex octahedral realization can have negative
curvature. Such realizations are not covered by Alexandrov's convex
metric theorem, so the argument cannot be carried over to them without
a new global nonoverlap theorem. In particular, the general CF008 family
and the overall six-vertex exclusion remain open.

No Lean files, build, CI, enumeration certificate, or solver proof is
used in this mathematical argument.

## Appendix: two original-polygon variants

Throughout this appendix the surface is embedded, every original face
is a positive-area convex polygon, and all original vertex curvatures
are nonnegative. Boundary contacts in the resulting net are allowed.
The following statements close additional curvature regions; they do
not close either entire family CF004 or CF006.

### A. A shortest diagonal of an original quadrilateral

Suppose a six-vertex surface has a vertex \(A\) adjacent to the four
vertices other than \(A,B\), and an original quadrilateral has cyclic
order \(A,u,B,v\). If

\[
             \kappa(B)\ge \tfrac12\angle uBv,                 \tag{5}
\]

then one of the two cut trees

\[
       \{Aw:w\ne A,B\}\cup\{Bu\},\qquad
       \{Aw:w\ne A,B\}\cup\{Bv\}                              \tag{6}
\]

gives an original-edge unfolding. In particular,
\(\kappa(B)\ge\pi/2\) is sufficient.

Indeed, the straight diagonal \(AB\) of the convex quadrilateral is
a globally shortest surface path, by the Euclidean chord lower bound.
The four original \(A\)-spokes and this diagonal therefore give a
star unfolding. Its two pieces on the sides of the diagonal are the
triangles \(ABu\) and \(ABv\), each attached to the rest solely
along its original \(B\)-edge. Their angles at \(B\) sum to
\(\angle uBv\). The smaller one fits inside the global empty
\(\kappa(B)\)-region. The rotation from Section 4 restores the whole
quadrilateral and replaces its diagonal cut by \(Bu\) or \(Bv\).
Equality in (5) is harmless: the moved triangle's interior is still
inside the open empty region, with possible contact only on its rays.

For a weakly convex quadrilateral, if \(u\) or \(v\) lies on the
segment \(AB\), the shortest path is already the original two-edge
path \(A-u-B\) or \(A-v-B\); the star cut is already (6).
Otherwise the two diagonal triangles have positive area and the same
surgery applies. Thus no strict-convexity assumption is hidden here.

In census labels the sufficient \(\pi/2\) cases are:

| Family | Target \(B\) | Source \(A\) | Four fixed cuts | One additional cut |
| --- | --- | --- | --- | --- |
| CF004 | 2 | 4 | `04,14,34,45` | `02` or `23` |
| CF004 | 0 | 5 | `15,25,35,45` | `01` or `02` |
| CF006 | 3 | 2 | `02,12,24,25` | `03` or `13` |
| CF006 | 2 | 3 | `03,13,34,35` | `02` or `12` |

Thus CF004 unfolds if \(\kappa(0)\ge\pi/2\) or
\(\kappa(2)\ge\pi/2\), and CF006 unfolds if
\(\kappa(2)\ge\pi/2\) or \(\kappa(3)\ge\pi/2\), always under
the all-vertex nonnegative-curvature hypothesis.

### B. Degree-three targets in CF006

CF006 has original faces

`0213, 024, 125, 245, 034, 135, 345`.

If \(\kappa(0)\ge2\pi/3\), one of the three trees

\[
             \{15,25,35,45\}\cup\{02\},\quad
             \{15,25,35,45\}\cup\{03\},\quad
             \{15,25,35,45\}\cup\{04\}                         \tag{7}
\]

unfolds the surface. Symmetrically, if \(\kappa(1)\ge2\pi/3\),
one of

\[
             \{04,24,34,45\}\cup\{12\},\quad
             \{04,24,34,45\}\cup\{13\},\quad
             \{04,24,34,45\}\cup\{15\}                         \tag{8}
\]

does so.

**Proof for \(B=0,A=5\).** The four triangles incident to \(A\)
have boundary cycle \(C=(1,2,4,3)\). Their complementary disk
consists of the quadrilateral \(0213\) and the triangles \(024\)
and \(034\). Each complementary face contains \(B\).

For every point \(z\in C\), the straight segments \(Az\) and
\(Bz\) lie in an original \(A\)-triangle and an original convex
\(B\)-face. The proof of (2) consequently gives

\[
              d_S(A,B)=\min_{z\in C}(|A-z|+|B-z|).             \tag{9}
\]

Use a minimizing broken segment as the final star cut, together with
the four original \(A\)-spokes. If \(z\) is one of \(2,3,4\),
this is already one of (7).

Suppose first that \(z\) lies in the interior of a boundary edge
\(uv\). The path develops to a straight segment \(A-z-B\).
If the complementary face is a triangle, both endpoints of \(uv\)
are adjacent to \(B\), and the two movable triangular seam ends
from Section 3 are available. If the complementary face is the
quadrilateral, \(uv\) is \(12\) or \(13\). Exactly one endpoint
\(u\), respectively \(2\) or \(3\), is adjacent to \(B\).
The pieces \(Azu\) and \(Bzu\) nevertheless form a triangular
seam end \(ABu\), attached to the rest only along \(Bu\).
There is no need for the other seam end to be triangular.

At a spatial degree-three vertex with convex incident faces, the three
face angles are the three spherical distances between its incident
unit edge directions. The spherical triangle inequality bounds each
face angle \(\beta\) by the sum of the other two. Hence

\[
       \beta\le \frac{\Theta_B}{2}
             =\pi-\frac{\kappa(B)}2
             \le\kappa(B),                                    \tag{10}
\]

where the last inequality uses \(\kappa(B)\ge2\pi/3\).
The angle at \(B\) in the available triangle \(ABu\) is at
most its original face angle \(\beta\), so (10) places the whole
moved triangle in the empty region. Detach along \(Bu\), rotate,
and rejoin \(Az\) and \(Bz\). This restores the original
triangle and the original convex face without interior overlap.
The resulting cuts are one of (7).

It remains to consider the endpoint \(z=1\), whose segment \(B1\)
is a quadrilateral diagonal rather than an original edge. A shortest
path through the marked vertex \(1\) forces that vertex to be flat,
and its development is straight \(A-1-B\). The quadrilateral's
two portions \(B12\) and \(B13\), together with the original
triangles \(A12\) and \(A13\), now form the two triangular
seam ends \(AB2\) and \(AB3\). At least one fits in the empty
region; for example, their smaller angle is at most \(\pi/2\),
and therefore below \(\kappa(B)\). Moving that triangle and
regluing \(B1\) restores the original quadrilateral. This also
aligns the two sides of the original \(A1\) cut. Keep \(A1\)
cut, or recut it without moving any face: the coincident boundary
segments are allowed. This gives exactly the five-edge spanning tree
in (7), not a four-edge cut with an uncut flat vertex. If \(B1\)
passes through another vertex of \(C\), apply (9) at that neighbor
of \(B\), reducing to the already finished endpoint case. In fact,
positive area of the intervening original \(A\)-triangle makes
\(z=1\) non-minimizing in that weak-diagonal configuration.

Interchanging \(0\leftrightarrow1\) and \(4\leftrightarrow5\)
preserves the incidence and proves (8). QED.

Combining A and B, any still-uncovered all-nonnegative-curvature
CF006 realization must satisfy

\[
 \kappa(0),\kappa(1)<\frac{2\pi}{3},\qquad
 \kappa(2),\kappa(3)<\frac\pi2.                                \tag{11}
\]

By Gauss--Bonnet, (11) forces
\(\kappa(4)+\kappa(5)>5\pi/3\), so one of these remaining
two vertices has curvature greater than \(5\pi/6\). This is a
reduction of the outstanding region, not a proof for that region.

## References

[1] B. Aronov and J. O'Rourke, *Nonoverlap of the Star Unfolding*,
Discrete & Computational Geometry **8** (1992), 219--250.
https://doi.org/10.1007/BF02293047

[2] J.-i. Itoh, J. O'Rourke, and C. Vilcu, *Star Unfolding Convex
Polyhedra via Quasigeodesic Loops*, Discrete & Computational Geometry
**44** (2010), 35--54. Lemma 7, p. 45, and the preceding discussion of
nongeneric shortest paths.
https://www.science.smith.edu/~jorourke/Papers/QstarDCG.pdf
https://doi.org/10.1007/s00454-009-9223-x

[3] A. D. Alexandrov, *Convex Polyhedra*, Springer, 2005. The intrinsic
realization theorem is also stated in [1], Appendix 1, including the
possibility of a doubly covered convex polygon.
