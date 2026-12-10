module

public import Ununfoldability.Vertex.SupportStrip
public import Ununfoldability.Vertex.TrailPlacement
public import Ununfoldability.Vertex.Noncrossing
public import Ununfoldability.Vertex.CertifiedPlacement
public import Ununfoldability.Vertex.VertexCopies
public import Ununfoldability.Vertex.SupportPairs
public import Ununfoldability.Vertex.ExposedVertices
public import Ununfoldability.Vertex.PlanarSupport
public import Ununfoldability.Vertex.SupportCompleteness
public import Ununfoldability.Vertex.PolygonSupport
public import Ununfoldability.Vertex.AntipodalCrossing
public import Ununfoldability.Vertex.CyclicSupport
public import Ununfoldability.Vertex.HullSideSupport
public import Ununfoldability.Vertex.Minima.Counts
public import Ununfoldability.Vertex.Minima.ModelCompleteness
public import Ununfoldability.Vertex.Minima.GeometricModel
public import Ununfoldability.Vertex.Minima.GeometricPlacement
public import Ununfoldability.Vertex.Minima.AffineHeight
public import Ununfoldability.Vertex.Minima.HullExclusion
public import Ununfoldability.Vertex.Minima.ResidualGeometry
public import Ununfoldability.Vertex.Minima.ResidualRealization
public import Ununfoldability.Vertex.Minima.DecisionCertificate
public import Ununfoldability.Vertex.Minima.Data
public import Ununfoldability.Vertex.Minima.Residuals
public import Ununfoldability.Vertex.Minima.ResidualWitness
public import Ununfoldability.Vertex.Minima.IncidenceData

/-!
# Vertex-unfolding proof components

This library contains the finite support replay, geometric model selection,
spatial residual bridges, and noninterlacing vertex-copy placements. The
latest continuation is an uncompiled draft. It does not assert the
unconditional nine-vertex unfolding theorem. Catalogue exhaustion for
embedded surfaces, the simple-polygon hull-order theorem, the interpretation
of whole-face gluing as surface cuts, and the remaining realization bridges
are recorded in
`docs/proof/vertex/lean-formalization.md`.
-/
