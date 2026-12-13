# Full minimum theorem: uncompiled draft

The complete source proof is assembled in
[`Ununfoldability/Vertex/Minimum.lean`](../../../Ununfoldability/Vertex/Minimum.lean).
No Lean invocation, elaboration, compilation, build, axiom audit, or CI was run
for this continuation. The declarations and finite kernel-reduction expressions
are **uncompiled drafts**, not kernel-verified results.

## Public statements

All names below are in `Ununfoldability.Vertex`.

| Declaration | Statement |
| --- | --- |
| `unfolds_of_vertices_le_nine` | Every `PolyhedralSurface` with at most nine original vertices has a vertex unfolding. |
| `ten_le_vertices` | A vertex-ununfoldable surface has at least ten vertices. |
| `fifteen_le_edges` | A vertex-ununfoldable surface has at least fifteen original edges. |
| `seven_le_faces` | A vertex-ununfoldable surface has at least seven original faces. |
| `exists_sharp_ununfoldable_surface` | One actual spherical surface has counts `(10,15,7)` and no vertex unfolding. |
| `sharp_minima` | The three obstruction-order sets have least elements `10`, `15`, and `7`. |
| `seven_face_equality_case` | A seven-face obstruction has ten vertices, fifteen edges, and all vertices cubic. |
| `fifteen_edge_equality_case` | A fifteen-edge obstruction has ten vertices, seven faces, and all vertices cubic. |

The positive edge/face corollaries are `unfolds_of_edges_le_fourteen` and
`unfolds_of_faces_le_six`.

## Exact geometric scope

`PolyhedralSurface` contains actual simple, positive-area planar polygon
regions, compatible affine Euclidean face charts, distinct spatial vertices
spanning three-space, exact common face cells, a spherical carrier, and a
simple three-connected original graph with valid cyclic links. Concave faces
and marked flat corners are allowed. This is the repository's embedded,
topologically convex class; it does not impose geometric convexity or convex
original faces.

`HasVertexUnfolding` uses arbitrary noncrossing partitions of original face
corners and arbitrary retained whole original edges. Its source is the
connected topological quotient of all points of all intact original faces.
The planar maps are Euclidean rigid motions, including reflections, and
distinct face interiors are disjoint. The definition imposes no support-trail
or catalogue restriction.

Neither model contains a census, rejection-soundness, or unfoldability field.
The public lower theorem takes only an actual surface and its vertex bound.

## Complete proof chain

1. **Original-cell census.** `IncidenceFan`, `FanEdgeIncidence`,
   `FanConnectivity`, and `FanLinks` build a combinatorial fan subdivision on
   the original vertices. These subdivisions are used for classification;
   they do not cut a concave geometric face in an unfolding.
2. **Normalized search.** `TriangulationDegree`, `TriangulationRename`, and
   `NormalizedStar` construct a maximal-degree star and its cyclic ordering,
   extend its labels to an actual permutation, and transport all search
   predicates. `TriangulationSearch.check_complete` proves the boundary
   extension search complete, and `TriangulationList` replays it on lists of
   sorted vertex triples, reading edge and neighbor counts from bit masks and
   accepting each closed leaf through a listed witness, a vertex with a
   disconnected link, or its triangle count. Its literal data
   have 13 order/degree cases, 28,321 partial states, 956 labeled
   completions, and 73 triangle-complex targets of orders four through nine.
3. **Return to original faces.** `FanCellMerge` and `FanDeletionPath` remove
   exactly the added diagonals, retaining every original edge and therefore
   three-connectivity. `CellCensusData` covers all 2,907 listed cell maps:
   19,766 deletions have explicit target permutations, and 31,334 blocked
   deletions have explicit separating cuts. Every permutation preserves
   entire face boundary codes. `CellCode` checks the permutations and cuts on
   list presentations of the cell maps and compares the renamed maps through
   bit masks of their edge keys.
   `CensusCompleteness.surface_cell_census` composes this argument without an
   external census-completeness premise.
4. **Actual geometry under relabeling.** `BoundaryReindexing` and
   `SurfaceReindexing` preserve each filled region, chart, original boundary,
   and the spherical carrier. `SurfaceReindexingUnfolding` pulls a general
   unfolding back to the original labels.
5. **Supported model selection.** `PolygonSupportOrder` derives alternating
   strict antipodal ports directly from a simple polygon boundary, using
   `RectangleCrossing`. Model indices and support functionals are constructed
   from the actual polygons. `CornerExclusion` proves the geometric
   cubic-corner and shared-triangle-corner exclusions, including flat cases.
6. **All residuals.** The strengthened original refinement table has 140
   rows: 84 direct trails, 16 global-hull exclusions, 13 shared-corner
   exclusions, 10 notch-band exclusions, and 17 additional-pair cases.
   `ResidualSurfaceGeometry` derives the additional pairs from actual
   complete hulls. `PentagonCorners`, `PentagonBand`, and `ResidualBand`
   derive the band contradiction from actual polygons and intersections.
   `StrictRefinementGeometry` covers every actual larger hull; its table
   has 213 larger-hull direct-trail assignments and 56 small-hull rows
   matched exactly to the original table. `CubeSurfaceGeometry` closes
   the supplemental cube case.
7. **Whole-face unfolding.** `MaskCertificate` replays the support
   certificate of each catalogue entry: every model assignment has a checked
   noncrossing support trail, an explicit exclusion, or a listed residual.
   Model domains and trail supports are bit masks, and the models of a face
   are read by boundary position from tables that `PositionalTables` checks
   once. `WholeFaceGluing`, `VertexUnfolding`, and
   `TrailVertexUnfolding` turn each supported noncrossing trail into a
   connected quotient and rigid placements of the intact faces.
   `CatalogueGeometry.catalogue_surface_hasVertexUnfolding` closes every
   catalogue branch. `unfolds_of_vertices_le_nine` combines it with the
   complete census and geometric relabeling.
8. **Matching obstruction and counts.** `SevenFacePolygons`,
   `SevenFaceIntersections`, and the spatial/radial modules construct
   `SevenFace.surface`, including all 21 pairwise common-cell checks and
   its sphere homeomorphism. `SevenFaceUnunfoldable` excludes general
   connected vertex unfoldings. The incidence inequalities then give the
   three sharp minima and cubic equality cases.

## Verification status

The current continuation used source review, static import/token checks,
and Python exact arithmetic/combinatorial replay. The replay checks literal
permutations, face boundaries, support choices, trails, and separating cuts.
Python and graph-isomorphism software are not premises of any Lean theorem.
The finite Lean proofs use ordinary `decide +kernel` expressions, which were
not executed in this continuation.

All theorem declarations in the vertex library have proof text. There are no
admitted proofs, custom axioms, or native evaluation proof shortcuts in that
library. The audit import lists include the new modules, but the audits have
not been run. Successful elaboration, kernel acceptance, and the practical
resource cost of the large finite checks remain unverified.
