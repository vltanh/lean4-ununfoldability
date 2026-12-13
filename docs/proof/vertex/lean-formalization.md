# Lean formalization of the vertex-unfolding minima

## Status

The minimum theorem and the Palomar entry points are in
[`Ununfoldability.Vertex.Minimum`](../../../Ununfoldability/Vertex/Minimum.lean) and
[`Palomar.Vertex.TopologicallyConvex.Solution`](../../../Palomar/Vertex/TopologicallyConvex/Solution.lean).

On 13 December 2026, Comparator and `con-ron` accepted
`smallSurfaceVertexUnfolding`, `sharpMinima`, `sharpExample`, and
`cubicEqualityCase` at the submitted commit `a8ab3d0`.
[Palomar preflight report](https://github.com/vltanh/lean4-ununfoldability/actions/runs/49138669207) ·
[Submitted source](https://github.com/vltanh/lean4-ununfoldability/tree/a8ab3d00e2287912079c85b9efe8dca1bf00ba0a) ·
[Selected declarations](../../palomar.md#vertex-unfolding-on-topologically-convex-surfaces)

The research draft dated 9 December 2026 describes the computer-assisted
proof and certificate replays at the stage before the full minimum theorem
was checked in Lean. [Count-minima draft](count-minima.md)

In the embedded polyhedral-sphere model, every surface with at most nine
original vertices admits a vertex unfolding and the sharp obstruction counts are

\[
V_{\min}=10,\qquad E_{\min}=15,\qquad F_{\min}=7.
\]

One surface attains the vertex, edge, and face bounds simultaneously. Any
obstruction with seven faces or fifteen edges attains the same bounds and
has degree three at every vertex.

The [proof report](current-draft.md) gives the statement list, surface and
unfolding definitions, and the proof chain.

## Main source map

| Layer | Main modules | Output |
| --- | --- | --- |
| Actual surface | `PolygonBoundary`, `PolygonRegion`, `PolyhedralSurface` | Simple filled polygon faces, exact common cells, isometric charts, full spatial span, spherical carrier, and original incidence data. |
| General unfolding | `VertexUnfolding` | Arbitrary noncrossing corner partitions and retained whole original edges; connected quotient of all intact face points; arbitrary Euclidean rigid face placements. |
| Polygon support geometry | `ExposedVertices`, `SupportCompleteness`, `RectangleCrossing`, `PolygonSupportOrder`, `Minima.GeometricModel` | Actual supporting functionals and admissible conservative model indices, derived from the simple original boundaries. |
| Geometric rejections | `Minima.HullExclusion`, `CornerGeometry`, `Minima.CornerExclusion` | Sound hull and cubic/shared-corner exclusions, including flat corners. |
| Complete refinements | `Minima.QuadrilateralRefinement`, `Minima.StrictRefinementGeometry`, `Minima.ExactResidualData` | Realized actual hulls in the finite refinement tables, with the geometric provenance needed by every residual branch. |
| Spatial residuals | `Minima.ResidualTetrahedral`, `ResidualQuadrilateral`, `Residual009`, `Residual033`, `Residual057`, `Residual068`, `ResidualSurfaceGeometry` | Genuine additional support pairs, with coefficients and reference planes derived internally. |
| Pentagon band | `NotchGeometry`, `PentagonCorners`, `Minima.PentagonBand`, `Minima.ResidualBand` | All notch-band exclusions from actual face geometry and embeddedness. |
| Support certificates | `Minima.Certificate`, `PositionalModels`, `PositionalTables`, `FastIncidence`, `MaskCertificate`, `Data`, `SupplementalData`, `SupportCatalogue` | Every model assignment of every catalogue entry has a noncrossing support trail, an explicit exclusion, or a listed residual; models are read by boundary position from tables checked once, and model domains and trail supports are bit masks. |
| Whole-face positive witnesses | `WholeFaceGluing`, `TrailVertexUnfolding`, `Minima.SurfaceSupportTrail` | A genuine vertex unfolding from each supported noncrossing certificate trail. |
| Original-map completion | `Minima.IncidenceFan`, `FanEdgeIncidence`, `FanConnectivity`, `FanLinks` | Closed fan triangle complex on the original labels, cyclic links, connected dual, and exact triangle count. |
| Exhaustive triangle search | `Minima.TriangulationSearch`, `TriangulationList`, `TriangulationDegree`, `TriangulationRename`, `NormalizedStar`, `TriangulationCells` | A complete normalized-star search, replayed on lists of sorted vertex triples with edge and neighbor counts read from bit masks, and actual cell-preserving census membership. |
| Deletion census | `Minima.CellComplex`, `CellCensusCertificate`, `CellCode`, `CellCensusData`, `FanCellMerge`, `FanDeletionPath`, `CensusCompleteness` | Every eligible original incidence through nine vertices appears up to a permutation preserving all face boundaries; the permutations and cuts are checked on list presentations of the cell maps, compared through bit masks of their edge keys. |
| Geometric relabeling | `BoundaryReindexing`, `SurfaceReindexing`, `SurfaceReindexingRotations`, `SurfaceReindexingUnfolding` | Actual regions, sphere carrier, corner order, and general unfoldings transport back to the input surface. |
| Complete catalogue geometry | `Minima.CatalogueGeometry` | Each catalogue entry admits a vertex unfolding from its geometric realization. |
| Sharp example | `SevenFacePolygons`, `SevenFaceIntersections`, `SevenFaceRadial`, `SevenFaceSpatial`, `SevenFaceExample`, `SevenFaceUnunfoldable` | An actual ten-vertex, fifteen-edge, seven-face sphere with no general vertex unfolding. |
| Final theorem | `Minimum` | The lower bounds, sharp minima, attaining example, and cubic equality cases in the stated model. |

## Finite proof data

The residual tables record direct trails, hull and shared-corner exclusions,
notch-band exclusions, and additional support pairs. The finite proof inputs
are committed Lean literals, and the soundness proofs use results checked by
`decide +kernel`. [Build and audit commands](../../verification.md#vertex-and-edge-count-minima)
