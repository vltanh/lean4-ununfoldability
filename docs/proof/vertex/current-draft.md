# Current uncompiled minimum-theorem draft

This checkpoint contains source proofs only. No Lean invocation, elaboration,
build, compilation, axiom audit, or CI run was performed for this continuation.
The full unconditional minimum theorem is **not yet assembled**.

## New geometric bridges

- `PolyhedralSurface` records actual simple polygon regions, affine Euclidean
  face charts, exact common cells, a spherical carrier, and a 3-connected
  original graph. It has no census-coverage or unfoldability field.
- `PolygonSupportOrder` derives the boundary-order condition for strict
  antipodal pairs from the actual simple polygon boundary. Its crossing
  argument is proved in `RectangleCrossing`; alternation is no longer an
  assumption supplied by the caller.
- `CornerExclusion.surface_not_cubicCornerExcluded` rules out the cubic
  omitted-corner cases using actual polygon regions and exact spatial face
  intersections, including flat corners.
- `WholeFaceGluing.supportTrail_wholeFace_vertex_unfolding` constructs a
  connected quotient of all points of the intact original faces, rigid
  disjoint planar placements, and noninterlacing original vertex copies.
- The tetrahedral, quadrilateral, 009, and 068 residual modules derive actual
  additional weak support pairs and select stored completion trails. The
  complementary-notch cases and the three-pentagon band remain to be joined
  to the actual-surface hypotheses.

## Seven-face obstruction

`SevenFaceHinge`, `SevenFaceCorner`, `RigidPlaneMaps`, and
`SevenFaceRigidObstruction` treat arbitrary Euclidean rigid placements,
including reflections. `SevenFaceSurface.no_connected_original_hinge_layout`
shows that no nonoverlapping layout can join its light and dark face groups
through original vertices.

The exact incidence data, 3-connectivity, spatial coordinates, and seven
isometric face charts are explicit. `SevenFaceRadial` gives the radial
homeomorphism with a sphere, and `SevenFaceSpatial.surfaceChart_sphere`
identifies the actual union of the seven charted regions with that sphere.
The remaining construction work is the canonical polygon-region certificates,
exact pairwise common cells, and assembly into `PolyhedralSurface`.

## Census extension

The supplemental support table covers 1,374 additional listed incidence types,
with 79,404 conservative assignments. Its only residual is the all-four-port
cube; `CubeCompletion` supplies a quadrilateral weak-support completion.
Together with the original 1,533 types, this removes the need to invoke a
separate small-face or triangulated-disk unfolding theorem for listed maps.

The normalized-star triangulation replay has 13 order/maximum-degree cases:
28,321 partial states, 956 labeled completions, and 73 target triangulation
types of orders four through nine. Every leaf stores an explicit vertex
permutation whose triangle image is checked exactly.

`TriangulationSearch.check_complete` proves the boundary-extension algorithm
complete for a normalized, dual-connected closed target. The proof follows
one missing target triangle at each extension and inducts on the number still
missing. `TriangulationData.normalized_census` connects that theorem to the
literal finite table. These Lean checks have not been executed.

What remains is the bridge from an arbitrary original incidence structure to
one of those normalized triangulations, and transport through the finite
edge-deletion catalogue. The data replay alone does not establish this bridge.

## What is still needed for the final theorem

1. Original-map triangulation, normalized-star relabeling, deletion closure,
   and transport of face geometry and unfoldings under incidence relabeling.
2. Selection of the refined support models from actual hull geometry, plus
   the remaining complementary-notch and three-pentagon residual arguments.
3. The completed seven-face `PolyhedralSurface` and the global faithful
   vertex-unfolding statement.
4. Composition of the at-most-nine-vertex theorem with that example. The
   already written incidence inequalities then give the sharp counts
   `(vertices, edges, faces) = (10, 15, 7)` and the cubic equality cases.

The checkpoint deliberately keeps these obligations visible. None is replaced
by a custom axiom, an admitted proof, or a field asserting the desired result.
