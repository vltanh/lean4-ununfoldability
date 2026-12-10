module

public import Ununfoldability.Vertex.Minima.SupplementalData.Part00
public import Ununfoldability.Vertex.Minima.QuadrilateralCoplanarity
public import Ununfoldability.Vertex.Minima.ResidualRealization

@[expose] public section

noncomputable section

/-!
# The sole supplemental cube residual

All six faces select their two strict diagonal pairs. The actual hull of
face zero consists of its four original vertices. A normal to its boundary
edge `0--3` gives either the weak pair `0--4` or `3--2`, including parallel
side cases. Both alternatives have literal noncrossing completion trails.
The support pair is derived from geometry, rather than assumed as a
certificate outcome. Uncompiled draft.
-/

namespace Ununfoldability.Vertex.Minima.CubeCompletion

open Set

abbrev entry : Entry := SupplementalData.Part00.entry0013

def original : Assignment := [4, 4, 4, 4, 4, 4]

abbrev rotations : VertexRotations := SupplementalData.Part00.entry0013_rotations

def alternatives : List Alternative := [
  ⟨⟨0, 0, 4⟩, [⟨2, 0, 5⟩, ⟨5, 5, 7⟩, ⟨1, 7, 0⟩,
    ⟨0, 0, 4⟩, ⟨4, 4, 1⟩, ⟨3, 1, 3⟩]⟩,
  ⟨⟨0, 2, 3⟩, [⟨2, 0, 5⟩, ⟨4, 5, 2⟩, ⟨0, 2, 3⟩,
    ⟨1, 3, 6⟩, ⟨5, 6, 1⟩, ⟨3, 1, 3⟩]⟩]

theorem alternatives_checked : HasAlternativeTrailsWith
    (fun t => IsRotationSystem entry.incidence rotations ∧ NoninterlacingTrail rotations t)
    entry.incidence (modelTable entry.incidence) original alternatives := by
  have hvalid : HasAlternativeTrails entry.incidence (modelTable entry.incidence)
      original alternatives := by decide +kernel
  have hr : IsRotationSystem entry.incidence rotations :=
    (checkRotationSystem_iff _ _).mp (by decide +kernel)
  refine ⟨hvalid.1, fun w hw => ⟨hvalid.2 w hw, hr, ?_⟩⟩
  apply (checkNoninterlacingTrail_iff _ _).mp
  exact List.all_eq_true.mp (by decide +kernel :
    alternatives.all (fun w => checkNoninterlacingTrail rotations w.trail) = true) w hw

def firstFace : Fin entry.incidence.faces.length := ⟨0, by decide⟩

/-- The actual convex quadrilateral supplies an adjacent pair. Its
extreme-point provenance is retained by the strict model-selection theorem. -/
theorem extra_pair_available (geom : FaceGeometry entry.incidence)
    (hboundary : SimplePolygonBoundary [0, 3, 2, 4] (geom.vertex firstFace))
    (hface : geom.region firstFace ⊆ convexHull ℝ
      ({geom.vertex firstFace 0, geom.vertex firstFace 3,
        geom.vertex firstFace 2, geom.vertex firstFace 4} : Set Plane))
    (hextreme : ∀ v ∈ ([0, 3, 2, 4] : List Nat), geom.vertex firstFace v ∈
      (convexHull ℝ ({geom.vertex firstFace 0, geom.vertex firstFace 3,
        geom.vertex firstFace 2, geom.vertex firstFace 4} : Set Plane)).extremePoints ℝ) :
    GeometricSupportPair geom firstFace 0 4 ∨
      GeometricSupportPair geom firstFace 2 3 := by
  let labels : Fin 4 → Nat := ![0, 3, 2, 4]
  let p : Fin 4 → Plane := ![geom.vertex firstFace 0, geom.vertex firstFace 3,
    geom.vertex firstFace 2, geom.vertex firstFace 4]
  have hp : ∀ i, p i = geom.vertex firstFace (labels i) := by
    intro i
    fin_cases i <;> rfl
  have hlabels : Function.Injective labels := by decide
  have hinj : Function.Injective p := by
    intro i j hij
    apply hlabels
    apply hboundary.vertex_inj
    · fin_cases i <;> simp [labels]
    · fin_cases j <;> simp [labels]
    · simpa only [hp i, hp j] using hij
  have hrange : Set.range p =
      ({geom.vertex firstFace 0, geom.vertex firstFace 3,
        geom.vertex firstFace 2, geom.vertex firstFace 4} : Set Plane) := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [p, labels]
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  have hext : ∀ i, p i ∈ (convexHull ℝ (Set.range p)).extremePoints ℝ := by
    intro i
    rw [hrange]
    rw [hp i]
    exact hextreme (labels i) (by fin_cases i <;> simp [labels])
  have hdis : Disjoint (segment ℝ (geom.vertex firstFace 0) (geom.vertex firstFace 3))
      (segment ℝ (geom.vertex firstFace 2) (geom.vertex firstFace 4)) :=
    simple_boundary_disjoint_segments hboundary (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
  rcases quadrilateral_adjacent_geometric_support geom firstFace 0 3 2 4
    hinj hext hdis hface with h | h
  · exact Or.inl h
  · exact Or.inr h.symm

/-- The cube branch now produces an actual connected rigid placement and
the checked local noncrossing connections from its actual face geometry. -/
theorem connected_rigid_placement (geom : FaceGeometry entry.incidence)
    (hm : ModelsGeometricallySupported geom (modelTable entry.incidence) original)
    (hc : ∀ f, IsConnected (geom.region f))
    (hboundary : SimplePolygonBoundary [0, 3, 2, 4] (geom.vertex firstFace))
    (hface : geom.region firstFace ⊆ convexHull ℝ
      ({geom.vertex firstFace 0, geom.vertex firstFace 3,
        geom.vertex firstFace 2, geom.vertex firstFace 4} : Set Plane))
    (hextreme : ∀ v ∈ ([0, 3, 2, 4] : List Nat), geom.vertex firstFace v ∈
      (convexHull ℝ ({geom.vertex firstFace 0, geom.vertex firstFace 3,
        geom.vertex firstFace 2, geom.vertex firstFace 4} : Set Plane)).extremePoints ℝ) :
    ∃ w ∈ alternatives, ∃ ht : IsSupportTrail entry.incidence
        (augmentTable (modelTable entry.incidence) original w.extra)
        (List.replicate (modelTable entry.incidence).length 0) w.trail,
      ∃ place : Fin w.trail.length → Plane → Plane,
        IsRotationSystem entry.incidence rotations ∧ NoninterlacingTrail rotations w.trail ∧
        IsRigidTrailPlacement ht geom place ∧
        IsConnected (⋃ i, place i '' geom.region (trailFace ht i)) := by
  apply alternative_trails_connected_rigid_placement
    (modelTable entry.incidence) original alternatives alternatives_checked geom
    (by simp [modelTable]) hm (by decide) hc
  rcases extra_pair_available geom hboundary hface hextreme with h | h
  · refine ⟨alternatives.getD 0 default, by decide, by decide, ?_⟩
    exact h
  · refine ⟨alternatives.getD 1 default, by decide, by decide, ?_⟩
    exact h

end Ununfoldability.Vertex.Minima.CubeCompletion

end
