# Independent audit of the continuous leaf kernel

Audited [local_conflicts.py](../../../scripts/vertex/counterexample_search/local_conflicts.py), specifically `sqrt_bounds`, `endpoint_dot_bounds`, `certify_universal_leaf_point`, `universal_certificate`, and the exact `--replay` interface.

**Conclusion.** The acceptance test is sound for exact rational coordinates, planar positive-area convex polygons in cyclic order, distinct consecutive corners, and an indicated shared hinge. Corner angles may range from pi/2 through pi, inclusive. The updated public `universal_certificate` validates the three polygons, hinge incidences, and exact witness coordinates; the lower-level `certify_universal_leaf_point` still assumes these premises.

## 1. The full orientation domains

Orient the middle plane by its cyclic normal. At the hinge, let its outgoing ray have angle zero and its previous ray have angle alpha, where `pi/2 <= alpha <= pi`. In the leaf's own orientation the corresponding two rays have angles zero and beta, where `pi/2 <= beta <= pi`.

For an orientation-preserving placement, let theta be the image angle of the leaf's outgoing ray. Local interior avoidance is exactly

`alpha <= theta <= 2*pi-beta`.

Thus the first endpoint maps `leaf_out -> middle_previous`; the second maps `leaf_previous -> middle_out`.

For an orientation-reversing placement, the image cone occupies angles `[theta-beta,theta]`. Its complete locally avoiding domain is

`alpha+beta <= theta <= 2*pi`.

Thus the first endpoint maps `leaf_previous -> middle_previous`; the second maps `leaf_out -> middle_out`.

Both domains sweep positively through width `2*pi-alpha-beta`, which belongs to `[0,pi]`. These are exactly the code's endpoint choices and sweep direction. Global avoidance implies this local avoidance. Checking the complete local domain therefore covers every globally avoiding placement, and may safely include placements that collide farther from the hinge.

## 2. Exact endpoint dot products

Let `g,f` be the source and target rays, and `ng,nf` their oriented plane normals. The endpoint isometry sends the orthonormal frame

`(g/|g|, (ng x g)/(|ng||g|))`

to

`(f/|f|, sign*(nf x f)/(|nf||f|))`.

Hence, for a source-plane vector `a` and middle-plane vector `q`,

`T(a).q = (a.g)(q.f)/sqrt(|g|^2|f|^2)`

`          + sign*(a.(ng x g))(q.(nf x f))/sqrt(|g|^2|f|^2|ng|^2|nf|^2)`.

This is the implemented expression. It works in arbitrary rational three-dimensional planes; the normals need not have unit length and can have different magnitudes.

For a nonnegative rational `x=p/q`, the code takes the integer square root of `p*q*2^(2b)` and divides by `q*2^b`. This gives a rigorous lower bound on `sqrt(x)`, with the next integer giving an upper bound unless the square root is exact. Division by this positive interval, with endpoint sorting for either numerator sign, gives a rigorous quotient enclosure. Summing the two intervals preserves enclosure, even though the radicals may be dependent. Insufficient precision can only reject a true certificate.

## 3. The continuous maximum

For each leaf side, `a = edge x ng` is its outward in-plane normal. With hinge as origin the polygon satisfies `a.x <= b`, where `b=a.(side_vertex-hinge) >= 0` by convexity.

Over either allowed rotation arc, the dot product `T(a).q` is a cosine. Its maximum is attained at an endpoint, or is `|a||q|` when the direction of `q` is inside the positively swept normal arc. The code first strictly bounds both endpoint values by `b`.

When both hinge corners are flat, `alpha=beta=pi`, the permitted arc has width zero. The code detects this case by the exact identities `(mf.mw)^2=|mf|^2|mw|^2` and `(gf.gw)^2=|gf|^2|gw|^2`. The preceding nonacute-angle tests and nonzero edge vectors ensure that these identities mean antiparallel rays, not parallel rays. There is then only one allowed placement per reflection class. Its endpoint inequalities completely check containment, so the code correctly skips the interior-maximum test. This special case avoids rejecting valid certificates merely because `q` points opposite a stationary side normal.

For an arc of width at most pi, an interior direction must satisfy both

`nf.(start_normal x q) >= 0` and `nf.(q x end_normal) >= 0`.

Writing `qp=nf x q`, these quantities are respectively `start_normal.(-qp)` and `end_normal.qp`. These are precisely `cross0` and `cross1` in the code. For a nonzero-width arc, a rigorously negative upper bound for either excludes the interior maximum. Otherwise the code imposes the stronger condition `b>0` and `|a|^2|q|^2 < b^2`. This is conservative and sound even when the true maximum is only an endpoint. At width exactly pi the two cross tests coincide in sign and select the correct closed semicircle, so the extension to right angles is valid.

Therefore every accepted point strictly satisfies every supporting inequality for every allowed placement, in both reflection classes. It lies in the interior of the leaf in all those placements. Two leaves certified with the same point cannot coexist without overlap.

## 4. Scope and checks

The LP and its sampled rotations only propose a rational point; their numerical status contributes no mathematical assertion. A negative result from the certificate is inconclusive.

Independent numerical sanity checks at 100 decimal digits compared 300 endpoint bounds against direct orthonormal-frame maps in arbitrary rational three-dimensional planes, including both orientation signs. Every direct value lay in its certified rational interval. Both returned trapezoid witnesses were also independently checked at 101 orientations across each complete orientation arc for each leaf and each reflection class. These are implementation checks; the argument above establishes the continuous assertion.

No blocker was found. The updated public checker rejects floating-point coordinates and verifies polygon convexity and planarity with exact half-plane tests. Polyhedron embedding and topology remain separate requirements of the global obstruction theorem.

## 5. Exact replay interface

The packaged [integer 13-gon certificate](../../../data/vertex/counterexample_search/integer_13gon_uniform.json) can be checked from the repository root with:

```sh
python scripts/vertex/counterexample_search/local_conflicts.py --replay data/vertex/counterexample_search/integer_13gon_uniform.json
```

This path uses the Python standard library only. It parses coordinates and witness points as exact rationals, validates each polygon, and checks each listed witness at every indicated middle port against every possible leaf corner. Each containment check covers the complete allowed rotation arcs and both reflection classes; it performs no LP search or orientation sampling. It also verifies that the number of completed checks equals the certificate's stated count.

The replay establishes exactly the indicated universal leaf containments. Combining the same witness point at two indicated ports gives a conflict between two distinct leaf faces, as explained in [the uniform-port obstruction](uniform-convex-port-obstruction.md). The certificate does not establish a closed three-dimensional polyhedron. The separate [global hinge reduction](global-hinge-conflict-reduction.md) explains what additional geometric and combinatorial evidence a counterexample requires.
