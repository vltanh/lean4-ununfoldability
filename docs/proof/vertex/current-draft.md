# Proof of the vertex-unfolding minima

The minimum theorem and its corollaries are in
[`Ununfoldability/Vertex/Minimum.lean`](../../../Ununfoldability/Vertex/Minimum.lean).
[Verification status](lean-formalization.md#status)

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
   disconnected link, or its triangle count. The target complexes have orders
   four through nine.
3. **Return to original faces.** `FanCellMerge` and `FanDeletionPath` remove
   exactly the added diagonals, retaining every original edge and therefore
   three-connectivity. `CellCensusData` certifies eligible deletions with
   explicit target permutations and blocked deletions with explicit
   separating cuts. Every permutation preserves entire face boundary codes.
   `CellCode` checks the permutations and cuts on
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
6. **Residual models.** The refinement table records direct trails,
   global-hull exclusions, shared-corner exclusions, notch-band exclusions,
   and additional support pairs.
   `ResidualSurfaceGeometry` derives the additional pairs from actual
   complete hulls. `PentagonCorners`, `PentagonBand`, and `ResidualBand`
   derive the band contradiction from actual polygons and intersections.
   `StrictRefinementGeometry` covers larger hulls using direct trails and
   matches to the small-hull table. `CubeSurfaceGeometry` handles the cube.
7. **Whole-face unfolding.** `MaskCertificate` replays the support
   certificate of each catalogue entry. Every model assignment has a checked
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
   `SevenFace.surface`, including the pairwise common-cell checks and
   its sphere homeomorphism. `SevenFaceUnunfoldable` excludes general
   connected vertex unfoldings. The incidence inequalities then give the
   sharp minima and cubic equality cases.
