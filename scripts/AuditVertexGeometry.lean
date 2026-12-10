/-
Audit of the vertex geometry and generic finite checkers, independent of the
generated certificate replay. Adapted from scripts/Audit.lean.
-/
module

public meta import Lean.Elab.Command
import all Ununfoldability.Vertex.Minima.GeometricPlacement
import all Ununfoldability.Vertex.AntipodalCrossing
import all Ununfoldability.Vertex.CyclicSupport
import all Ununfoldability.Vertex.VertexCopies
import all Ununfoldability.Vertex.Minima.GeometricModel
import all Ununfoldability.Vertex.Minima.ResidualRealization
import all Ununfoldability.Vertex.SupportStrip
import all Ununfoldability.Vertex.TrailPlacement
import all Ununfoldability.Vertex.ExposedVertices
import all Ununfoldability.Vertex.PlanarSupport
import all Ununfoldability.Vertex.SupportPairs
import all Ununfoldability.Vertex.SupportCompleteness
import all Ununfoldability.Vertex.PolygonSupport
import all Ununfoldability.Vertex.HullSideSupport
import all Ununfoldability.Vertex.Noncrossing
import all Ununfoldability.Vertex.CertifiedPlacement
import all Ununfoldability.Vertex.Minima.Counts
import all Ununfoldability.Vertex.Minima.Boundary
import all Ununfoldability.Vertex.Minima.BoxLookup
import all Ununfoldability.Vertex.Minima.Certificate
import all Ununfoldability.Vertex.Minima.DecisionDomain
import all Ununfoldability.Vertex.Minima.DecisionCertificate
import all Ununfoldability.Vertex.Minima.HullGeometry
import all Ununfoldability.Vertex.Minima.HullCardinality
import all Ununfoldability.Vertex.Minima.HullExclusion
import all Ununfoldability.Vertex.Minima.Incidence
import all Ununfoldability.Vertex.Minima.ResidualCertificate
import all Ununfoldability.Vertex.Minima.ResidualGeometry
import all Ununfoldability.Vertex.Minima.ResidualWitness
import all Ununfoldability.Vertex.Minima.ModelCompleteness
import all Ununfoldability.Vertex.Minima.AffineHeight

/-!
Every audited module is imported with `import all`, making its private proof
bodies available. Selection is by the declaration's module, not its public
namespace, so private declarations and generated auxiliaries are included.

Only Lean's standard `propext`, `Classical.choice`, and `Quot.sound` axioms are
allowed. This rejects admitted proofs and custom axioms. The audit deliberately
excludes the generated support, incidence, and residual data, as well as the
`Residuals` wrapper that imports them; their replay is audited separately.
-/

open Lean Elab Command

elab "#audit_vertex_geometry" : command => do
  let env ← getEnv
  let targets : List Name := [
    `Ununfoldability.Vertex.Minima.GeometricPlacement,
    `Ununfoldability.Vertex.AntipodalCrossing,
    `Ununfoldability.Vertex.CyclicSupport,
    `Ununfoldability.Vertex.VertexCopies,
    `Ununfoldability.Vertex.Minima.GeometricModel,
    `Ununfoldability.Vertex.Minima.ResidualRealization,
    `Ununfoldability.Vertex.SupportStrip,
    `Ununfoldability.Vertex.TrailPlacement,
    `Ununfoldability.Vertex.ExposedVertices,
    `Ununfoldability.Vertex.PlanarSupport,
    `Ununfoldability.Vertex.SupportPairs,
    `Ununfoldability.Vertex.SupportCompleteness,
    `Ununfoldability.Vertex.PolygonSupport,
    `Ununfoldability.Vertex.HullSideSupport,
    `Ununfoldability.Vertex.Noncrossing,
    `Ununfoldability.Vertex.CertifiedPlacement,
    `Ununfoldability.Vertex.Minima.Counts,
    `Ununfoldability.Vertex.Minima.Boundary,
    `Ununfoldability.Vertex.Minima.BoxLookup,
    `Ununfoldability.Vertex.Minima.Certificate,
    `Ununfoldability.Vertex.Minima.DecisionDomain,
    `Ununfoldability.Vertex.Minima.DecisionCertificate,
    `Ununfoldability.Vertex.Minima.HullGeometry,
    `Ununfoldability.Vertex.Minima.HullCardinality,
    `Ununfoldability.Vertex.Minima.HullExclusion,
    `Ununfoldability.Vertex.Minima.Incidence,
    `Ununfoldability.Vertex.Minima.ResidualCertificate,
    `Ununfoldability.Vertex.Minima.ResidualGeometry,
    `Ununfoldability.Vertex.Minima.ResidualWitness,
    `Ununfoldability.Vertex.Minima.ModelCompleteness,
    `Ununfoldability.Vertex.Minima.AffineHeight]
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
