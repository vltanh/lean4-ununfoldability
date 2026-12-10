module

public import Ununfoldability.Vertex.AntipodalCrossing
public import Ununfoldability.Vertex.CertifiedPlacement
public import Ununfoldability.Vertex.CornerGeometry
public import Ununfoldability.Vertex.CyclicSupport
public import Ununfoldability.Vertex.ExposedVertices
public import Ununfoldability.Vertex.HullSideSupport
public import Ununfoldability.Vertex.Minima.AffineHeight
public import Ununfoldability.Vertex.Minima.Boundary
public import Ununfoldability.Vertex.Minima.BoxLookup
public import Ununfoldability.Vertex.Minima.Certificate
public import Ununfoldability.Vertex.Minima.CevianGeometry
public import Ununfoldability.Vertex.Minima.CornerExclusion
public import Ununfoldability.Vertex.Minima.Counts
public import Ununfoldability.Vertex.Minima.CubeCompletion
public import Ununfoldability.Vertex.Minima.Data
public import Ununfoldability.Vertex.Minima.DecisionCertificate
public import Ununfoldability.Vertex.Minima.DecisionDomain
public import Ununfoldability.Vertex.Minima.GeometricModel
public import Ununfoldability.Vertex.Minima.GeometricPlacement
public import Ununfoldability.Vertex.Minima.HullCardinality
public import Ununfoldability.Vertex.Minima.HullExclusion
public import Ununfoldability.Vertex.Minima.HullGeometry
public import Ununfoldability.Vertex.Minima.Incidence
public import Ununfoldability.Vertex.Minima.IncidenceData
public import Ununfoldability.Vertex.Minima.ModelCompleteness
public import Ununfoldability.Vertex.Minima.QuadrilateralCoplanarity
public import Ununfoldability.Vertex.Minima.Residual009
public import Ununfoldability.Vertex.Minima.Residual068
public import Ununfoldability.Vertex.Minima.ResidualCertificate
public import Ununfoldability.Vertex.Minima.ResidualData
public import Ununfoldability.Vertex.Minima.ResidualGeometry
public import Ununfoldability.Vertex.Minima.ResidualQuadrilateral
public import Ununfoldability.Vertex.Minima.ResidualRealization
public import Ununfoldability.Vertex.Minima.ResidualTetrahedral
public import Ununfoldability.Vertex.Minima.ResidualWitness
public import Ununfoldability.Vertex.Minima.Residuals
public import Ununfoldability.Vertex.Minima.SupplementalData
public import Ununfoldability.Vertex.Minima.TetrahedralSupport
public import Ununfoldability.Vertex.Minima.TriangleBarycentric
public import Ununfoldability.Vertex.Minima.TriangulationCertificate
public import Ununfoldability.Vertex.Minima.TriangulationData
public import Ununfoldability.Vertex.Minima.TriangulationSearch
public import Ununfoldability.Vertex.Noncrossing
public import Ununfoldability.Vertex.PlanarSupport
public import Ununfoldability.Vertex.PolygonArcs
public import Ununfoldability.Vertex.PolygonBoundary
public import Ununfoldability.Vertex.PolygonRegion
public import Ununfoldability.Vertex.PolygonSupport
public import Ununfoldability.Vertex.PolygonSupportOrder
public import Ununfoldability.Vertex.PolyhedralSurface
public import Ununfoldability.Vertex.RectangleCrossing
public import Ununfoldability.Vertex.RigidPlaneMaps
public import Ununfoldability.Vertex.SevenFaceConnectivity
public import Ununfoldability.Vertex.SevenFaceCorner
public import Ununfoldability.Vertex.SevenFaceHinge
public import Ununfoldability.Vertex.SevenFaceKite
public import Ununfoldability.Vertex.SevenFacePentagon
public import Ununfoldability.Vertex.SevenFaceRadial
public import Ununfoldability.Vertex.SevenFaceRigidObstruction
public import Ununfoldability.Vertex.SevenFaceSpatial
public import Ununfoldability.Vertex.SevenFaceSurface
public import Ununfoldability.Vertex.SupportCompleteness
public import Ununfoldability.Vertex.SupportPairs
public import Ununfoldability.Vertex.SupportStrip
public import Ununfoldability.Vertex.TrailPlacement
public import Ununfoldability.Vertex.VertexCopies
public import Ununfoldability.Vertex.WholeFaceGluing

/-!
# Vertex-unfolding proof components

This continuation is an uncompiled draft. It includes actual polygon-order
geometry, connected whole-face gluing, spatial residual arguments, the
seven-face rigid obstruction, and a normalized-star census checker with
its boundary-extension completeness proof. The full minimum theorem still
requires the original-incidence census bridge, the remaining notch
realization arguments, and assembly of the final surface statements.
See `docs/proof/vertex/current-draft.md` for the precise checkpoint status.
-/
