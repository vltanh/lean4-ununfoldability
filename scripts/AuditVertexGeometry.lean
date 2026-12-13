/-
Audit of the vertex geometry and generic finite checkers, independent of the
generated certificate replay. Adapted from scripts/Audit.lean.
-/
module

public meta import Lean.Elab.Command
import all Ununfoldability.Vertex.AntipodalCrossing
import all Ununfoldability.Vertex.BoundaryReindexing
import all Ununfoldability.Vertex.CertifiedPlacement
import all Ununfoldability.Vertex.CornerGeometry
import all Ununfoldability.Vertex.CyclicSupport
import all Ununfoldability.Vertex.ExposedVertices
import all Ununfoldability.Vertex.HullSideSupport
import all Ununfoldability.Vertex.Minima.AffineHeight
import all Ununfoldability.Vertex.Minima.Boundary
import all Ununfoldability.Vertex.Minima.CellCensusCertificate
import all Ununfoldability.Vertex.Minima.CellCode
import all Ununfoldability.Vertex.Minima.CellComplex
import all Ununfoldability.Vertex.Minima.Certificate
import all Ununfoldability.Vertex.Minima.CevianGeometry
import all Ununfoldability.Vertex.Minima.CornerExclusion
import all Ununfoldability.Vertex.Minima.Counts
import all Ununfoldability.Vertex.Minima.FanConnectivity
import all Ununfoldability.Vertex.Minima.FanEdgeIncidence
import all Ununfoldability.Vertex.Minima.FanLinks
import all Ununfoldability.Vertex.Minima.FastIncidence
import all Ununfoldability.Vertex.Minima.GeometricModel
import all Ununfoldability.Vertex.Minima.GeometricPlacement
import all Ununfoldability.Vertex.Minima.HullCardinality
import all Ununfoldability.Vertex.Minima.HullExclusion
import all Ununfoldability.Vertex.Minima.HullGeometry
import all Ununfoldability.Vertex.Minima.Incidence
import all Ununfoldability.Vertex.Minima.KeyMask
import all Ununfoldability.Vertex.Minima.IncidenceFan
import all Ununfoldability.Vertex.Minima.MaskCertificate
import all Ununfoldability.Vertex.Minima.ModelCompleteness
import all Ununfoldability.Vertex.Minima.PentagonBand
import all Ununfoldability.Vertex.Minima.PositionalModels
import all Ununfoldability.Vertex.Minima.PositionalTables
import all Ununfoldability.Vertex.Minima.QuadrilateralCoplanarity
import all Ununfoldability.Vertex.Minima.QuadrilateralRefinement
import all Ununfoldability.Vertex.Minima.RealizedHulls
import all Ununfoldability.Vertex.Minima.ResidualCertificate
import all Ununfoldability.Vertex.Minima.ResidualGeometry
import all Ununfoldability.Vertex.Minima.ResidualRealization
import all Ununfoldability.Vertex.Minima.ResidualWitness
import all Ununfoldability.Vertex.Minima.StrictRefinement
import all Ununfoldability.Vertex.Minima.StrictRefinementGeometry
import all Ununfoldability.Vertex.Minima.TetrahedralSupport
import all Ununfoldability.Vertex.Minima.TriangleBarycentric
import all Ununfoldability.Vertex.Minima.TriangulationCertificate
import all Ununfoldability.Vertex.Minima.TriangulationDegree
import all Ununfoldability.Vertex.Minima.TriangulationList
import all Ununfoldability.Vertex.Minima.TriangulationRename
import all Ununfoldability.Vertex.Minima.TriangulationSearch
import all Ununfoldability.Vertex.Noncrossing
import all Ununfoldability.Vertex.NotchGeometry
import all Ununfoldability.Vertex.PentagonCorners
import all Ununfoldability.Vertex.PlanarSupport
import all Ununfoldability.Vertex.PolygonArcs
import all Ununfoldability.Vertex.PolygonBoundary
import all Ununfoldability.Vertex.PolygonRegion
import all Ununfoldability.Vertex.PolygonRegionTools
import all Ununfoldability.Vertex.PolygonSectors
import all Ununfoldability.Vertex.PolygonSupport
import all Ununfoldability.Vertex.PolygonSupportOrder
import all Ununfoldability.Vertex.PolyhedralSurface
import all Ununfoldability.Vertex.RectangleCrossing
import all Ununfoldability.Vertex.RigidPlaneMaps
import all Ununfoldability.Vertex.SevenFaceConnectivity
import all Ununfoldability.Vertex.SevenFaceCorner
import all Ununfoldability.Vertex.SevenFaceExample
import all Ununfoldability.Vertex.SevenFaceHinge
import all Ununfoldability.Vertex.SevenFaceIntersections
import all Ununfoldability.Vertex.SevenFaceKite
import all Ununfoldability.Vertex.SevenFacePentagon
import all Ununfoldability.Vertex.SevenFacePolygons
import all Ununfoldability.Vertex.SevenFaceRadial
import all Ununfoldability.Vertex.SevenFaceRigidObstruction
import all Ununfoldability.Vertex.SevenFaceSpatial
import all Ununfoldability.Vertex.SevenFaceSurface
import all Ununfoldability.Vertex.SevenFaceUnunfoldable
import all Ununfoldability.Vertex.SupportCompleteness
import all Ununfoldability.Vertex.SupportPairs
import all Ununfoldability.Vertex.SupportStrip
import all Ununfoldability.Vertex.SurfaceReindexing
import all Ununfoldability.Vertex.SurfaceReindexingRotations
import all Ununfoldability.Vertex.SurfaceReindexingUnfolding
import all Ununfoldability.Vertex.TrailPlacement
import all Ununfoldability.Vertex.TrailVertexUnfolding
import all Ununfoldability.Vertex.VertexCopies
import all Ununfoldability.Vertex.VertexUnfolding
import all Ununfoldability.Vertex.WholeFaceGluing
/-!
Every audited module is imported with `import all`, making its private proof
bodies available. Selection is by the declaration's module, not its public
namespace, so private declarations and generated auxiliaries are included.

Only Lean's standard `propext`, `Classical.choice`, and `Quot.sound` axioms are
allowed. This rejects admitted proofs and custom axioms. The audit deliberately
excludes the generated support and residual data, as well as the
`Residuals` wrapper that imports them; their replay is audited separately.
-/

open Lean Elab Command

elab "#audit_vertex_geometry" : command => do
  let env ← getEnv
  let targets : List Name := [
    `Ununfoldability.Vertex.AntipodalCrossing,
    `Ununfoldability.Vertex.BoundaryReindexing,
    `Ununfoldability.Vertex.CertifiedPlacement,
    `Ununfoldability.Vertex.CornerGeometry,
    `Ununfoldability.Vertex.CyclicSupport,
    `Ununfoldability.Vertex.ExposedVertices,
    `Ununfoldability.Vertex.HullSideSupport,
    `Ununfoldability.Vertex.Minima.AffineHeight,
    `Ununfoldability.Vertex.Minima.Boundary,
    `Ununfoldability.Vertex.Minima.CellCensusCertificate,
    `Ununfoldability.Vertex.Minima.CellCode,
    `Ununfoldability.Vertex.Minima.CellComplex,
    `Ununfoldability.Vertex.Minima.Certificate,
    `Ununfoldability.Vertex.Minima.CevianGeometry,
    `Ununfoldability.Vertex.Minima.CornerExclusion,
    `Ununfoldability.Vertex.Minima.Counts,
    `Ununfoldability.Vertex.Minima.FanConnectivity,
    `Ununfoldability.Vertex.Minima.FanEdgeIncidence,
    `Ununfoldability.Vertex.Minima.FanLinks,
    `Ununfoldability.Vertex.Minima.FastIncidence,
    `Ununfoldability.Vertex.Minima.GeometricModel,
    `Ununfoldability.Vertex.Minima.GeometricPlacement,
    `Ununfoldability.Vertex.Minima.HullCardinality,
    `Ununfoldability.Vertex.Minima.HullExclusion,
    `Ununfoldability.Vertex.Minima.HullGeometry,
    `Ununfoldability.Vertex.Minima.Incidence,
    `Ununfoldability.Vertex.Minima.KeyMask,
    `Ununfoldability.Vertex.Minima.IncidenceFan,
    `Ununfoldability.Vertex.Minima.MaskCertificate,
    `Ununfoldability.Vertex.Minima.ModelCompleteness,
    `Ununfoldability.Vertex.Minima.PentagonBand,
    `Ununfoldability.Vertex.Minima.PositionalModels,
    `Ununfoldability.Vertex.Minima.PositionalTables,
    `Ununfoldability.Vertex.Minima.QuadrilateralCoplanarity,
    `Ununfoldability.Vertex.Minima.QuadrilateralRefinement,
    `Ununfoldability.Vertex.Minima.RealizedHulls,
    `Ununfoldability.Vertex.Minima.ResidualCertificate,
    `Ununfoldability.Vertex.Minima.ResidualGeometry,
    `Ununfoldability.Vertex.Minima.ResidualRealization,
    `Ununfoldability.Vertex.Minima.ResidualWitness,
    `Ununfoldability.Vertex.Minima.StrictRefinement,
    `Ununfoldability.Vertex.Minima.StrictRefinementGeometry,
    `Ununfoldability.Vertex.Minima.TetrahedralSupport,
    `Ununfoldability.Vertex.Minima.TriangleBarycentric,
    `Ununfoldability.Vertex.Minima.TriangulationCertificate,
    `Ununfoldability.Vertex.Minima.TriangulationDegree,
    `Ununfoldability.Vertex.Minima.TriangulationList,
    `Ununfoldability.Vertex.Minima.TriangulationRename,
    `Ununfoldability.Vertex.Minima.TriangulationSearch,
    `Ununfoldability.Vertex.Noncrossing,
    `Ununfoldability.Vertex.NotchGeometry,
    `Ununfoldability.Vertex.PentagonCorners,
    `Ununfoldability.Vertex.PlanarSupport,
    `Ununfoldability.Vertex.PolygonArcs,
    `Ununfoldability.Vertex.PolygonBoundary,
    `Ununfoldability.Vertex.PolygonRegion,
    `Ununfoldability.Vertex.PolygonRegionTools,
    `Ununfoldability.Vertex.PolygonSectors,
    `Ununfoldability.Vertex.PolygonSupport,
    `Ununfoldability.Vertex.PolygonSupportOrder,
    `Ununfoldability.Vertex.PolyhedralSurface,
    `Ununfoldability.Vertex.RectangleCrossing,
    `Ununfoldability.Vertex.RigidPlaneMaps,
    `Ununfoldability.Vertex.SevenFaceConnectivity,
    `Ununfoldability.Vertex.SevenFaceCorner,
    `Ununfoldability.Vertex.SevenFaceExample,
    `Ununfoldability.Vertex.SevenFaceHinge,
    `Ununfoldability.Vertex.SevenFaceIntersections,
    `Ununfoldability.Vertex.SevenFaceKite,
    `Ununfoldability.Vertex.SevenFacePentagon,
    `Ununfoldability.Vertex.SevenFacePolygons,
    `Ununfoldability.Vertex.SevenFaceRadial,
    `Ununfoldability.Vertex.SevenFaceRigidObstruction,
    `Ununfoldability.Vertex.SevenFaceSpatial,
    `Ununfoldability.Vertex.SevenFaceSurface,
    `Ununfoldability.Vertex.SevenFaceUnunfoldable,
    `Ununfoldability.Vertex.SupportCompleteness,
    `Ununfoldability.Vertex.SupportPairs,
    `Ununfoldability.Vertex.SupportStrip,
    `Ununfoldability.Vertex.SurfaceReindexing,
    `Ununfoldability.Vertex.SurfaceReindexingRotations,
    `Ununfoldability.Vertex.SurfaceReindexingUnfolding,
    `Ununfoldability.Vertex.TrailPlacement,
    `Ununfoldability.Vertex.TrailVertexUnfolding,
    `Ununfoldability.Vertex.VertexCopies,
    `Ununfoldability.Vertex.VertexUnfolding,
    `Ununfoldability.Vertex.WholeFaceGluing]
  for target in targets do
    unless env.header.moduleNames.contains target do
      throwError "Missing audited module: {target}"
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut failures : Array String := #[]
  let mut checked := 0
  for moduleName in env.header.moduleNames, moduleData in env.header.moduleData do
    if (`Ununfoldability.Vertex).isPrefixOf moduleName then
      unless targets.contains moduleName do
        throwError "Unexpected vertex dependency; add an explicit import all and audit target: {moduleName}"
      for decl in moduleData.constNames do
        let axioms ← liftCoreM <| collectAxioms decl
        let unexpected := axioms.filter fun ax => !allowed.contains ax
        unless unexpected.isEmpty do
          failures := failures.push s!"{decl}: {unexpected.toList}"
        checked := checked + 1
  unless failures.isEmpty do
    throwError ("Unexpected axioms:\n" ++ "\n".intercalate failures.toList)
  logInfo s!"Audited {checked} declarations in {targets.length} vertex geometry and generic-checker modules, including private declarations: only Lean's standard axioms."

#audit_vertex_geometry
