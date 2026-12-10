module

public import Ununfoldability.Vertex.CyclicSupport
public import Ununfoldability.Vertex.VertexCopies

@[expose] public section

noncomputable section

/-!
# Geometric input to a checked entry, with the unresolved branches visible

The face regions, spatial coordinates, affine face charts, and geometric
boundary-diagonal condition select a supported assignment and rule out the
global-hull rejection. The finite checker then either constructs a connected
rigid vertex-copy placement or returns exactly a cubic-corner rejection or
a member of its explicit residual list.

No model indices, support directions, vertex-copy placement, or global-hull
soundness assumption are supplied as hypotheses. The remaining two branches
are retained in the conclusion. Thus this theorem composes the current proof
components without asserting the still-unfinished geometric minimum theorem.

This source is an uncompiled draft.
-/

namespace Ununfoldability.Vertex.Minima

open Set

/-- The current geometry/certificate/vertex-copy pipeline in one theorem.
The diagonal condition must still be derived from a formal simple-polygon
model; coverage applies to the specified entry, not to arbitrary incidence
types. The successful branch includes the actual quotient position map.
Its label-preservation, facewise injectivity, and noninterlacing properties
are supplied by the general theorems in `VertexCopies`. -/
theorem checked_entry_geometric_vertexCopy_reduction
    (e : Entry) (rotations : VertexRotations)
    (hcheck : checkTreeEntry e = true)
    (hnoncrossing : checkNoncrossingWitnesses e.incidence rotations e.trails = true)
    (geom : FaceGeometry e.incidence)
    (hn : 0 < e.incidence.faces.length)
    (hconnected : ∀ f, IsConnected (geom.region f))
    (hnodup : ∀ f : Fin e.incidence.faces.length,
      (e.incidence.faces.getD f.val []).Nodup)
    (hface : ∀ f, geom.region f ⊆ convexHull ℝ (faceVertices geom f : Set Plane))
    (hdiagonals : ∀ f, ExtremeBoundaryDiagonals geom f)
    (point : Nat → Space)
    (chart : Fin e.incidence.faces.length → Plane →ᵃ[ℝ] Space)
    (hchart : ∀ f v, v ∈ e.incidence.faces.getD f.val [] →
      chart f (geom.vertex f v) = point v)
    (hbounded : ∀ f : Fin e.incidence.faces.length,
      ∀ v ∈ e.incidence.faces.getD f.val [], v < e.incidence.vertices)
    (hinjective : Set.InjOn point (Finset.range e.incidence.vertices : Set Nat))
    (hspan : affineSpan ℝ
      (point '' (Finset.range e.incidence.vertices : Set Nat)) = ⊤) :
    ∃ a ∈ assignments e.incidence,
      ModelsGeometricallySupported geom (modelTable e.incidence) a ∧
      LocalHullOmissions e.incidence (modelTable e.incidence) a point ∧
      ¬ HullExcluded e.incidence (modelTable e.incidence) a ∧
      ((∃ (t : Trail)
          (ht : IsNoncrossingSupportTrail e.incidence (modelTable e.incidence) a rotations t)
          (place : Fin t.length → Plane → Plane)
          (copyPosition : VertexCopy ht.1 → Plane),
        IsRigidTrailPlacement ht.1 geom place ∧
        IsConnected (⋃ i, place i '' geom.region (trailFace ht.1 i)) ∧
        ∀ c : TrailCorner e.incidence t,
          copyPosition (cornerCopy ht.1 c) =
            place c.position (geom.vertex (trailFace ht.1 c.position) c.vertex)) ∨
        CubicCornerExcluded e.incidence (modelTable e.incidence) a ∨
        a ∈ e.residuals) := by
  obtain ⟨a, ha, hsupported, hlocal, hhull⟩ :=
    exists_supported_assignment_not_hullExcluded_of_boundary_diagonals
      geom hnodup hface hdiagonals point chart hchart hbounded hinjective hspan
  refine ⟨a, ha, hsupported, hlocal, hhull, ?_⟩
  have hcover := checkTreeEntry_noncrossing_sound e rotations
    hcheck hnoncrossing a ha
  rcases hcover with htrail | hhull' | hcorner | hresidual
  · obtain ⟨t, ht⟩ := htrail
    obtain ⟨place, copyPosition, hrigid, hc, hcopy, _⟩ :=
      supportTrail_connected_vertexCopy_placement ht geom hsupported hn hconnected
    exact Or.inl ⟨t, ht, place, copyPosition, hrigid, hc, hcopy⟩
  · exact False.elim (hhull hhull')
  · exact Or.inr (Or.inl hcorner)
  · exact Or.inr (Or.inr hresidual)

end Ununfoldability.Vertex.Minima

end
