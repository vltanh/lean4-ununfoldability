# Lean formalization of the full vertex-unfolding minimum

## Status

The minimum theorem and the Palomar entry points are in
[`Ununfoldability.Vertex.Minimum`](../../../Ununfoldability/Vertex/Minimum.lean) and
[`Palomar.Vertex.TopologicallyConvex.Solution`](../../../Palomar/Vertex/TopologicallyConvex/Solution.lean).
The vertex package is pending full kernel verification.

The assembled statements establish, in the explicit embedded spherical
polyhedral class, that every surface with at most nine original vertices
admits a vertex unfolding and that the sharp obstruction counts are

\[
V_{\min}=10,\qquad E_{\min}=15,\qquad F_{\min}=7.
\]

One actual surface attains all three bounds. Seven-face and fifteen-edge
obstructions have counts `(10,15,7)` and all vertices cubic. The declarations
do not assume membership in a catalogue, support-model realizability,
geometric rejection soundness, or a specialized class of unfolding witnesses.

The [current draft report](current-draft.md) gives the exact statement list,
surface and unfolding definitions, proof chain, finite counts, and limitations.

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
| Complete catalogue geometry | `Minima.CatalogueGeometry` | All 2,907 catalogue entries admit vertex unfoldings from their actual geometric realizations. |
| Sharp example | `SevenFacePolygons`, `SevenFaceIntersections`, `SevenFaceRadial`, `SevenFaceSpatial`, `SevenFaceExample`, `SevenFaceUnunfoldable` | An actual ten-vertex, fifteen-edge, seven-face sphere with no general vertex unfolding. |
| Final theorem | `Minimum` | The unrestricted lower theorem in the stated class, three least-value statements, the sharp example, and cubic equality cases. |

Earlier reduction lemmas remain useful independently. Their explicit premises
describe their local scope; the final theorem now discharges those premises
through the modules above.

## Finite proof data

The original support census has 1,533 entries. The supplemental census adds
1,374, giving 2,907 cell maps through nine vertices. The normalized triangle
search has 73 target types and 956 labeled completions. Deletion closure uses
19,766 explicit target permutations and 31,334 explicit separating cuts.

The original 29 conservative residuals refine to 140 checked rows:
84 direct trails, 16 hull exclusions, 13 shared-corner exclusions, 10
notch-band exclusions, and 17 additional-pair cases. The strict larger-hull
table has 213 direct-trail assignments and 56 exact reuses of small-hull rows.

All finite proof inputs are committed Lean literals. The generic soundness
proofs consume the results of `decide +kernel`; there is no trusted Python,
graph-isomorphism program, external solver, or native-evaluation proof oracle.
The kernel-reduction expressions themselves remain unexecuted in this draft.

## Review and later verification

Source review checked the mathematical dependency chain, pinned Mathlib API
names, dependent relabeling interfaces, finite witness consistency, import
existence and cycles, audit imports, and prohibited proof placeholders.
Independent reviews covered the census/deletion proof, the actual geometric
residuals, the general unfolding model, relabeling, and the final endpoints.
These checks do not establish successful elaboration or kernel acceptance.

The existing edge Palomar comparator configuration is unchanged. The separate
vertex proof entry points have not undergone comparator or registry review.
Future build/audit commands are documented in the [verification guide](../../verification.md);
none was invoked for this continuation.
