module

public import Ununfoldability.Vertex.Minima.CevianGeometry
public import Ununfoldability.Vertex.Minima.QuadrilateralCoplanarity
public import Ununfoldability.Vertex.Minima.ResidualData

@[expose] public section

noncomputable section

/-!
# The actual three-pentagon residual `V9E15_009`

All six omitted-vertex coefficients are extracted from actual hull
containment and simple boundary-edge avoidance. A zero coefficient gives
one of the six literal extra pairs. If all six are positive, three actual
cevian intersections coincide and cross two nonincident boundary edges of
face7, contradicting its original simple boundary. No plane-intersection
case split, generic-position premise, or assumed support alternative is
used. The final theorem consumes the stored noninterlacing completions.
Uncompiled draft.
-/

namespace Ununfoldability.Vertex.Minima.Residual009

open Set
open ResidualData

abbrev incidence : Incidence := residual22.incidence

local instance : NeZero incidence.faces.length := ⟨by decide +kernel⟩
abbrev table : List (List Model) := refinementTable incidence residual22.original
def assignment : Assignment := List.replicate incidence.faces.length 0

def hull : Fin incidence.faces.length → Fin 3 → Nat :=
  ![![0, 6, 7], ![0, 7, 8], ![1, 2, 4], ![1, 4, 5], ![2, 3, 4],
    ![3, 1, 2], ![3, 5, 4], ![6, 8, 7]]

theorem models_supported (geom : FaceGeometry incidence)
    (hhull : ∀ f : Fin incidence.faces.length,
      FaceTriangleHull geom f (hull f 0) (hull f 1) (hull f 2)) :
    ModelsGeometricallySupported geom table assignment := by
  have hpairs : ∀ f : Fin incidence.faces.length,
      (selectedModel table assignment f.val).pairs ⊆
        allPairs [hull f 0, hull f 1, hull f 2] := by decide +kernel
  intro f p hp
  exact (hhull f).pairs_supported p (hpairs f hp)

theorem alternatives_valid :
    HasAlternativeTrails incidence table assignment residual22.alternatives := by
  have hchecked := residual22_checked
  unfold checkResidualEntry at hchecked
  obtain ⟨code, hcode, hvalid⟩ := checkResidualRows_sound residual22 table
    (assignmentsFor table) residual22.outcomes
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hchecked).2).2
    assignment (by decide +kernel)
  have heq : code = 3 := by simpa only [residual22, List.mem_singleton] using hcode
  subst code
  exact hvalid

theorem alternatives_noncrossing :
    HasAlternativeTrailsWith
      (fun t => IsRotationSystem incidence residual22_rotations ∧
        NoninterlacingTrail residual22_rotations t)
      incidence table assignment residual22.alternatives := by
  have hr := (checkNoncrossingWitnesses_iff incidence residual22_rotations
    ⟨residual22.trails ++ residual22.alternatives.map Alternative.trail⟩).mp
      residual22_noncrossing
  refine ⟨alternatives_valid.1, ?_⟩
  intro w hw
  refine ⟨alternatives_valid.2 w hw, hr.1, ?_⟩
  have hmem : w.trail ∈ residual22.trails ++ residual22.alternatives.map Alternative.trail :=
    List.mem_append_right _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
  have hib : i < (⟨residual22.trails ++ residual22.alternatives.map Alternative.trail⟩ : Array Trail).size := hi
  have ht := hr.2 i (List.mem_range.mpr hib)
  rw [← Array.getElem_eq_getD (h := hib) []] at ht
  change NoninterlacingTrail residual22_rotations
    ((residual22.trails ++ residual22.alternatives.map Alternative.trail)[i]) at ht
  simpa only [heq] using ht

/-- The exact geometric extra-pair disjunction of the stored `009`
residual. Coefficients, nonzero heights, and crossing witnesses are all
constructed inside the proof. -/
theorem extra_supported
    (geom : FaceGeometry incidence)
    (hboundary : ∀ f : Fin incidence.faces.length,
      SimplePolygonBoundary (incidence.faces.getD f.val []) (geom.vertex f))
    (point : Nat → Space)
    (chart : Fin incidence.faces.length → Plane →ᵃ[ℝ] Space)
    (hchart_injective : ∀ f, Function.Injective (chart f))
    (hchart : ∀ f : Fin incidence.faces.length, ∀ v ∈ incidence.faces.getD f.val [],
      chart f (geom.vertex f v) = point v)
    (hinjective : Set.InjOn point (Finset.range incidence.vertices : Set Nat))
    (hspan : affineSpan ℝ (Set.range (fun i : Fin incidence.vertices => point i.val)) = ⊤)
    (hhull : ∀ f : Fin incidence.faces.length,
      FaceTriangleHull geom f (hull f 0) (hull f 1) (hull f 2)) :
    ∃ w ∈ residual22.alternatives, ∃ hf : w.extra.face < incidence.faces.length,
      GeometricSupportPair geom ⟨w.extra.face, hf⟩ w.extra.entry w.extra.exit := by
  have havoid := vertexAvoidsNonincidentEdges_of_simple_boundary geom hboundary
  have h5 : FaceTriangleHull geom 5 3 1 2 := hhull 5
  have h6 : FaceTriangleHull geom 6 3 5 4 := hhull 6
  have h7 : FaceTriangleHull geom 7 6 8 7 := hhull 7
  obtain ⟨a0, b0, c0, ha0, hb0, hc0, hs0, hp0⟩ := h5.exists_strict_coefficients (v := 0)
    havoid (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨a8, b8, c8, ha8, hb8, hc8, hs8, hp8⟩ := h5.exists_strict_coefficients (v := 8)
    havoid (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨d0, e0, f0, hd0, he0, hf0, ht0, hq0⟩ := h6.exists_strict_coefficients (v := 0)
    havoid (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨d6, e6, f6, hd6, he6, hf6, ht6, hq6⟩ := h6.exists_strict_coefficients (v := 6)
    havoid (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨u1, v1, w1, hu1, hv1, hw1, huSum1, hr1⟩ := h7.exists_strict_coefficients (v := 1)
    havoid (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨u5, v5, w5, hu5, hv5, hw5, huSum5, hr5⟩ := h7.exists_strict_coefficients (v := 5)
    havoid (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases hz0 : c0 = 0
  · exact ⟨residual22.alternatives.getD 0 default, by decide +kernel, by decide +kernel,
      h5.support_of_local_combination ha0.le hb0.le hs0 hp0 hz0⟩
  by_cases hz8 : c8 = 0
  · exact ⟨residual22.alternatives.getD 1 default, by decide +kernel, by decide +kernel,
      (h5.support_of_local_combination ha8.le hb8.le hs8 hp8 hz8).symm⟩
  by_cases hz0' : f0 = 0
  · exact ⟨residual22.alternatives.getD 2 default, by decide +kernel, by decide +kernel,
      h6.support_of_local_combination hd0.le he0.le ht0 hq0 hz0'⟩
  by_cases hz6 : f6 = 0
  · exact ⟨residual22.alternatives.getD 3 default, by decide +kernel, by decide +kernel,
      (h6.support_of_local_combination hd6.le he6.le ht6 hq6 hz6).symm⟩
  by_cases hz1 : w1 = 0
  · exact ⟨residual22.alternatives.getD 4 default, by decide +kernel, by decide +kernel,
      h7.support_of_local_combination hu1.le hv1.le huSum1 hr1 hz1⟩
  by_cases hz5 : w5 = 0
  · exact ⟨residual22.alternatives.getD 5 default, by decide +kernel, by decide +kernel,
      h7.support_of_local_combination hu5.le hv5.le huSum5 hr5 hz5⟩
  have fpoint0 : PositiveTriangleCombination point 0 3 1 2 :=
    ⟨a0, b0, c0, ha0, hb0, lt_of_le_of_ne hc0 (Ne.symm hz0), hs0,
      h5.spatial_equation point (chart 5) (hchart 5) (by decide +kernel) hs0 hp0⟩
  have fpoint8 : PositiveTriangleCombination point 8 3 1 2 :=
    ⟨a8, b8, c8, ha8, hb8, lt_of_le_of_ne hc8 (Ne.symm hz8), hs8,
      h5.spatial_equation point (chart 5) (hchart 5) (by decide +kernel) hs8 hp8⟩
  have gpoint0 : PositiveTriangleCombination point 0 3 5 4 :=
    ⟨d0, e0, f0, hd0, he0, lt_of_le_of_ne hf0 (Ne.symm hz0'), ht0,
      h6.spatial_equation point (chart 6) (hchart 6) (by decide +kernel) ht0 hq0⟩
  have gpoint6 : PositiveTriangleCombination point 6 3 5 4 :=
    ⟨d6, e6, f6, hd6, he6, lt_of_le_of_ne hf6 (Ne.symm hz6), ht6,
      h6.spatial_equation point (chart 6) (hchart 6) (by decide +kernel) ht6 hq6⟩
  have hpoint1 : PositiveTriangleCombination point 1 6 8 7 :=
    ⟨u1, v1, w1, hu1, hv1, lt_of_le_of_ne hw1 (Ne.symm hz1), huSum1,
      h7.spatial_equation point (chart 7) (hchart 7) (by decide +kernel) huSum1 hr1⟩
  have hpoint5 : PositiveTriangleCombination point 5 6 8 7 :=
    ⟨u5, v5, w5, hu5, hv5, lt_of_le_of_ne hw5 (Ne.symm hz5), huSum5,
      h7.spatial_equation point (chart 7) (hchart 7) (by decide +kernel) huSum5 hr5⟩
  have h18 : point 1 ≠ point 8 := by
    intro heq
    have := hinjective (by decide +kernel : 1 ∈ (Finset.range incidence.vertices : Set Nat))
      (by decide +kernel : 8 ∈ (Finset.range incidence.vertices : Set Nat)) heq
    omega
  have h56 : point 5 ≠ point 6 := by
    intro heq
    have := hinjective (by decide +kernel : 5 ∈ (Finset.range incidence.vertices : Set Nat))
      (by decide +kernel : 6 ∈ (Finset.range incidence.vertices : Set Nat)) heq
    omega
  obtain ⟨T, hT18, hT56⟩ := three_cevian_configuration_crosses point hspan
    (h6.spatial_affineIndependent point (chart 6) (hchart_injective 6) (hchart 6))
    (h7.spatial_affineIndependent point (chart 7) (hchart_injective 7) (hchart 7))
    h18 h56 fpoint0 fpoint8 gpoint0 gpoint6 hpoint1 hpoint5
  have hd := simple_boundary_disjoint_segments (hboundary 7)
    (a := 1) (b := 8) (d := 5) (y := 6)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hT18' : T ∈ chart 7 '' segment ℝ (geom.vertex 7 1) (geom.vertex 7 8) := by
    rw [image_segment, hchart 7 1 (by decide +kernel), hchart 7 8 (by decide +kernel)]
    exact openSegment_subset_segment ℝ _ _ hT18
  have hT56' : T ∈ chart 7 '' segment ℝ (geom.vertex 7 5) (geom.vertex 7 6) := by
    rw [image_segment, hchart 7 5 (by decide +kernel), hchart 7 6 (by decide +kernel)]
    exact openSegment_subset_segment ℝ _ _ hT56
  obtain ⟨p, hp, hpT⟩ := hT18'
  obtain ⟨q, hq, hqT⟩ := hT56'
  have hpq : p = q := hchart_injective 7 (hpT.trans hqT.symm)
  exact False.elim (Set.disjoint_left.mp hd hp (by simpa only [← hpq] using hq))

/-- Connected rigid placement using one of the six actual stored
noninterlacing completion trails, with its support availability proved. -/
theorem connected_rigid_placement
    (geom : FaceGeometry incidence)
    (hboundary : ∀ f : Fin incidence.faces.length,
      SimplePolygonBoundary (incidence.faces.getD f.val []) (geom.vertex f))
    (point : Nat → Space)
    (chart : Fin incidence.faces.length → Plane →ᵃ[ℝ] Space)
    (hchart_injective : ∀ f, Function.Injective (chart f))
    (hchart : ∀ f : Fin incidence.faces.length, ∀ v ∈ incidence.faces.getD f.val [],
      chart f (geom.vertex f v) = point v)
    (hinjective : Set.InjOn point (Finset.range incidence.vertices : Set Nat))
    (hspan : affineSpan ℝ (Set.range (fun i : Fin incidence.vertices => point i.val)) = ⊤)
    (hhull : ∀ f : Fin incidence.faces.length,
      FaceTriangleHull geom f (hull f 0) (hull f 1) (hull f 2))
    (hc : ∀ f, IsConnected (geom.region f)) :
    ∃ w ∈ residual22.alternatives,
      ∃ ht : IsSupportTrail incidence (augmentTable table assignment w.extra)
          (List.replicate table.length 0) w.trail,
        ∃ place : Fin w.trail.length → Plane → Plane,
          IsRotationSystem incidence residual22_rotations ∧
          NoninterlacingTrail residual22_rotations w.trail ∧
          IsRigidTrailPlacement ht geom place ∧
          IsConnected (⋃ i, place i '' geom.region (trailFace ht i)) := by
  apply alternative_trails_connected_rigid_placement table assignment
    residual22.alternatives alternatives_noncrossing geom (by decide +kernel)
    (models_supported geom hhull) (by decide +kernel) hc
  exact extra_supported geom hboundary point chart hchart_injective hchart hinjective hspan hhull

end Ununfoldability.Vertex.Minima.Residual009

end
