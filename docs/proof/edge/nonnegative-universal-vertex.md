# Nonnegative curvature and an original universal vertex

## Theorem

Let \(S\) be an embedded polyhedral sphere with positive-area, weakly
convex original faces. Suppose every original vertex \(w\) has intrinsic
curvature

\[
\kappa(w)=2\pi-\sum_{f\ni w}\angle_f(w)\ge0.
\]

If an original vertex \(v\) is adjacent to every other original vertex,
then cutting all original edges incident to \(v\) gives a nonoverlapping
original-edge unfolding. Boundary contacts are allowed.

The spatial realization need not be convex. The theorem depends on its
intrinsic metric and the fact that its prescribed spokes are straight
embedded segments.

## Proof

For any other original vertex \(w\), the original edge \(vw\) has length

\[
\ell(vw)=|v-w|.
\]

Every surface path from \(v\) to \(w\), regarded as a curve in the
original ambient Euclidean space, has length at least \(|v-w|\).
Equality forces its image to be the straight segment \(vw\).
Embeddedness therefore makes the original edge the unique intrinsic
shortest path between these two vertices.

The intrinsic metric of \(S\) is a Euclidean polyhedral metric on a
sphere with cone angles at most \(2\pi\). Alexandrov's realization
theorem identifies it isometrically with a convex polyhedral surface,
possibly a doubly covered convex polygon. This is an intrinsic
identification: original faces and edges need not become facets and
edges of the convex realization.

Apply the intrinsic star-unfolding theorem at \(v\). Its shortest paths
to all positive-curvature vertices are exactly the prescribed original
spokes. The theorem says that their planar development has disjoint
interiors. It applies when the source is itself a vertex, as explicitly
used in Itoh--O'Rourke--Vilcu [2], pp. 47--48. If \(v\) is flat, it is
an ordinary allowed source point.

Any other original vertex of zero curvature is intrinsically regular.
Its original spoke is a unique shortest path, disjoint from the other
original spokes except at \(v\). Add that path as a slit in the star
unfolding. This makes no change to the planar image, so nonoverlap is
preserved. Thus all original spokes can be cut, including those to
flat marked vertices.

These spokes form a spanning tree on the original vertices. Their
dual complement is consequently a spanning tree on the original faces.
No original face is cut through its interior. Each remains an intrinsic
Euclidean polygon, and its development is a rigid planar copy. Hence
the resulting star development is the required original-edge unfolding.
QED.

## Exact applications to the six-vertex census

The following lists use the original census labels. Concatenated digits
denote unordered original edges.

| Family | Universal source | Cut edges | Retained hinges |
|---|---:|---|---|
| CF007 | 5 | `05,15,25,35,45` | `03,04,12,14,23,34` |
| CF009 | 4 | `04,14,24,34,45` | `02,05,13,15,23,25,35` |
| CF009 | 5 | `05,15,25,35,45` | `02,04,13,14,23,24,34` |

Thus the single displayed CF007 tree works throughout its entire
all-nonnegative-curvature stratum. Each of the two displayed CF009
trees works throughout that family's entire all-nonnegative-curvature
stratum.

For CF007, the notation

\[
(X,P,Q,C,A,B)=(0,1,2,3,4,5)
\]

turns the cut set into the five spokes from \(B\), and the retained
hinges into

\[
\{XA,XC,AC,AP,PQ,QC\}.
\]

This is the same prescribed tree as in the
[supported-petal result](cf007-supported-petal-region.md),
but the present hypothesis is independent of that result's coordinate
inequalities.

## Scope of the imported facts and of this conclusion

Aronov--O'Rourke [1] proves star nonoverlap, starting with a generic
noncorner source and unique paths. For vertex sources and shortest-path
ties, use the explicit extension and constructions in [2], rather than
silently discarding [1]'s initial generic assumptions. No ties arise
for the original spokes in the present theorem.

The flat convex carrier is part of the Alexandrov convention, not an
extra convexity assumption on the given surface: [1], Section 6 and
Appendix 1 explicitly include doubly covered polygons. Adding the
flat marked vertices by slits does not change the developed planar
union.

All original curvatures, including the source curvature, must satisfy
the stated hypothesis. This argument gives no conclusion when the
source is the sole negative-curvature vertex. It closes the stated
strata, not either entire family and not the six-vertex problem.

The separate [octahedral surgery theorem](cf008-nonnegative-curvature.md)
also closes the nonnegative-curvature stratum of CF008, which has no
universal vertex. Thus any obstruction in CF007, CF008, or CF009 must
have at least one negative-curvature vertex. This conclusion does not
exclude an obstruction with such a vertex.

## References

[1] B. Aronov and J. O'Rourke, *Nonoverlap of the Star Unfolding*,
Discrete & Computational Geometry **8** (1992), 219--250.
Theorem 9.1; Section 6; Appendix 1.
https://doi.org/10.1007/BF02293047
https://link.springer.com/content/pdf/10.1007/BF02293047.pdf

[2] J.-i. Itoh, J. O'Rourke, and C. Vilcu, *Star Unfolding Convex
Polyhedra via Quasigeodesic Loops*, Discrete & Computational Geometry
**44** (2010), 35--54. The discussion on p. 44 allows choosing one
shortest path in case of ties; pp. 47--48 explicitly use a vertex source.
https://doi.org/10.1007/s00454-009-9223-x
https://www.science.smith.edu/~jorourke/Papers/QstarDCG.pdf

[3] A. D. Alexandrov, *Convex Polyhedra*, Springer, 2005. The realization
theorem, including the doubly covered convex polygon case, is also
stated in [1], Appendix 1.
