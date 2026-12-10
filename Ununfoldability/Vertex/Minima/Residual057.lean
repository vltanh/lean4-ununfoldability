module

public import Ununfoldability.Vertex.Minima.ResidualPolygonGeometry

@[expose] public section

noncomputable section

/-!
# The complementary-notch completion of residual `V9E15_057`

The reversed original pentagon has boundary order `3-0-8-1-2`. Its
embedded intersection with the triangular-hull quadrilateral at `0-3`
forces the complementary-notch combination used by the affine-height
argument. All coefficients and the proper reference plane are derived
from actual polygon regions. Uncompiled draft.
-/

namespace Ununfoldability.Vertex.Minima.Residual057

open Set ResidualData

abbrev incidence : Incidence := residual26.incidence

local instance : NeZero incidence.faces.length := ⟨by decide +kernel⟩
abbrev table : List (List Model) := refinementTable incidence residual26.original
def assignment : Assignment := List.replicate incidence.faces.length 0

def hull : Fin incidence.faces.length → Fin 3 → Nat :=
  ![![0, 7, 8], ![1, 2, 4], ![2, 3, 4], ![5, 3, 4],
    ![0, 6, 7], ![1, 5, 4], ![6, 8, 7], ![3, 1, 2]]

theorem models_supported (geom : FaceGeometry incidence)
    (hhull : ∀ f, FaceTriangleHull geom f (hull f 0) (hull f 1) (hull f 2)) :
    ModelsGeometricallySupported geom table assignment := by
  have hpairs : ∀ f : Fin incidence.faces.length,
      (selectedModel table assignment f.val).pairs ⊆ allPairs [hull f 0, hull f 1, hull f 2] := by
    decide +kernel
  intro f p hp
  exact (hhull f).pairs_supported p (hpairs f hp)

theorem alternatives_valid : HasAlternativeTrails incidence table assignment residual26.alternatives := by
  have hchecked := residual26_checked
  unfold checkResidualEntry at hchecked
  obtain ⟨code, hcode, hvalid⟩ := checkResidualRows_sound residual26 table
    (assignmentsFor table) residual26.outcomes
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hchecked).2).2
    assignment (by decide +kernel)
  have heq : code = 3 := by simpa only [residual26, List.mem_singleton] using hcode
  subst code
  exact hvalid

theorem alternatives_noncrossing : HasAlternativeTrailsWith
    (fun t => IsRotationSystem incidence residual26_rotations ∧
      NoninterlacingTrail residual26_rotations t)
    incidence table assignment residual26.alternatives :=
  residual_alternatives_noncrossing residual26 residual26_rotations assignment
    alternatives_valid residual26_noncrossing

theorem extra_supported
    (polygon : (f : Fin incidence.faces.length) → PolygonRegion (incidence.faces.getD f.val []))
    (point : Nat → Space) (chart : Fin incidence.faces.length → Plane →ᵃ[ℝ] Space)
    (hchart : ∀ f, ∀ v ∈ incidence.faces.getD f.val [], chart f ((polygon f).vertex v) = point v)
    (hinjective : Set.InjOn point (Finset.range incidence.vertices : Set Nat))
    (hspan : affineSpan ℝ (Set.range (fun i : Fin incidence.vertices => point i.val)) = ⊤)
    (hhull : ∀ f, FaceTriangleHull (geometryOfPolygons polygon) f
      (hull f 0) (hull f 1) (hull f 2))
    (hmeet : chart 7 '' (polygon 7).region ∩ chart 3 '' (polygon 3).region ⊆
      segment ℝ (point 0) (point 3)) :
    ∃ w ∈ residual26.alternatives, ∃ hf : w.extra.face < incidence.faces.length,
      GeometricSupportPair (geometryOfPolygons polygon) ⟨w.extra.face, hf⟩
        w.extra.entry w.extra.exit := by
  let geom := geometryOfPolygons polygon
  have havoid := vertexAvoidsNonincidentEdges_of_simple_boundary geom
    (fun f => (polygon f).simple_boundary)
  have h3 : FaceTriangleHull geom 3 5 3 4 := hhull 3
  have h4 : FaceTriangleHull geom 4 0 6 7 := hhull 4
  have h5 : FaceTriangleHull geom 5 1 5 4 := hhull 5
  have h6 : FaceTriangleHull geom 6 6 8 7 := hhull 6
  have h7 : FaceTriangleHull geom 7 3 1 2 := hhull 7
  obtain ⟨a0, b0, c0, ha0, hb0, hc0, hsum0, hlocal0⟩ :=
    h7.exists_strict_coefficients (v := 0) havoid
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨a8, b8, c8, ha8, hb8, hc8, hsum8, hlocal8⟩ :=
    h7.exists_strict_coefficients (v := 8) havoid
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases hc0zero : c0 = 0
  · exact ⟨residual26.alternatives.getD 1 default, by decide +kernel, by decide +kernel,
      h7.support_of_local_combination ha0.le hb0.le hsum0 hlocal0 hc0zero⟩
  by_cases hc8zero : c8 = 0
  · exact ⟨residual26.alternatives.getD 2 default, by decide +kernel, by decide +kernel,
      (h7.support_of_local_combination ha8.le hb8.le hsum8 hlocal8 hc8zero).symm⟩
  have hcorner : TriangularHullCorner (polygon 3) 0 := {
    before := 5
    after := 3
    third := 4
    neighbors := by decide +kernel
    third_mem := by decide +kernel
    omitted := by decide +kernel
    noncollinear := h3.area_ne_zero
    hull_containment := h3.region_subset }
  have hpointne : point 0 ≠ point 3 := by
    intro heq
    have hlabel := hinjective (by decide) (by decide) heq
    norm_num at hlabel
  obtain ⟨r, q, p, hr, hq, hp, hsumNotch, hlocalNotch⟩ :=
    pentagon_notch_coefficients_of_shared_triangular_corner
      (polygon 7).reverse (polygon 3) 3 0 8 1 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (pentagonFrontier_of_boundaryEdges (polygon 7).reverse 3 0 8 1 2 (by decide +kernel))
      (by decide +kernel) h7.area_ne_zero h7.region_subset
      ⟨a0, b0, c0, ha0, hb0, lt_of_le_of_ne hc0 (Ne.symm hc0zero), hsum0, hlocal0⟩
      ⟨a8, b8, c8, ha8, hb8, lt_of_le_of_ne hc8 (Ne.symm hc8zero), hsum8, hlocal8⟩
      hcorner (by decide +kernel) (chart 7) (chart 3) (point 0) (point 3) hpointne
      (hchart 7 0 (by decide)) (hchart 7 3 (by decide))
      (hchart 3 0 (by decide)) (hchart 3 3 (by decide)) hmeet
  have hnotch : point 0 = p • point 1 + q • point 8 + r • point 3 := by
    have heq := affine_map_of_three_point_combination (chart 7) hsumNotch hlocalNotch
    have heq' : point 0 = r • point 3 + q • point 8 + p • point 1 := by
      simpa only [PolygonRegion.reverse, hchart 7 0 (by decide), hchart 7 3 (by decide),
        hchart 7 8 (by decide), hchart 7 1 (by decide)] using heq
    simpa only [add_comm, add_left_comm, add_assoc] using heq'
  obtain ⟨a, beta, alpha, ha, hbeta, halpha, hsum6, hlocal6⟩ :=
    h5.exists_strict_coefficients (v := 6) havoid
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨ell, b, c, hell, hb, hc, hsum5, hlocal5⟩ :=
    h4.exists_strict_coefficients (v := 5) havoid
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨d, f, e, hd, hf, he, hsum1, hlocal1⟩ :=
    h6.exists_strict_coefficients (v := 1) havoid
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hpoint6 := h5.spatial_equation point (chart 5) (hchart 5) (by decide) hsum6 hlocal6
  have hpoint5 := h4.spatial_equation point (chart 4) (hchart 4) (by decide) hsum5 hlocal5
  have hpoint1 := h6.spatial_equation point (chart 6) (hchart 6) (by decide) hsum1 hlocal1
  have hpoint0 := h7.spatial_equation point (chart 7) (hchart 7) (by decide) hsum0 hlocal0
  let reference : AffineSubspace ℝ Space :=
    affineSpan ℝ ({point 5, point 3, point 4} : Set Space)
  have h0plane : point 0 ∈ reference :=
    convexHull_subset_affineSpan _ (h3.spatial_mem point (chart 3) (hchart 3) (by decide))
  have h3plane : point 3 ∈ reference := mem_affineSpan ℝ (by simp)
  have h4plane : point 4 ∈ reference := mem_affineSpan ℝ (by simp)
  have h5plane : point 5 ∈ reference := mem_affineSpan ℝ (by simp)
  have hplane : ∀ i ∈ ([0, 3, 4, 5] : List (Fin 9)), point i.val ∈ reference := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact h0plane
    · exact h3plane
    · exact h4plane
    · exact h5plane
  have hflat : c = 0 ∨ c0 = 0 := by
    apply v057_flat_alternative_of_spatial_relations (fun i : Fin 9 => point i.val)
      hspan reference ⟨point 0, h0plane⟩ (affineSpan_triangle_space_ne_top _ _ _) hplane
      a alpha beta ell b c d e f p q r c0 b0 a0
      ha (by linarith) hb hc he hf hp hq
      (by linarith) hsum5 (by linarith) (by linarith) (by linarith)
    · change point 6 = a • point 1 + alpha • point 4 + beta • point 5
      simpa only [add_comm, add_left_comm, add_assoc] using hpoint6
    · exact hpoint5
    · change point 1 = d • point 6 + e • point 7 + f • point 8
      simpa only [add_comm, add_left_comm, add_assoc] using hpoint1
    · exact hnotch
    · change point 0 = c0 • point 2 + b0 • point 1 + a0 • point 3
      simpa only [add_comm, add_left_comm, add_assoc] using hpoint0
  have hczero : c = 0 := hflat.resolve_right hc0zero
  exact ⟨residual26.alternatives.getD 0 default, by decide +kernel, by decide +kernel,
    h4.support_of_local_combination hell.le hb.le hsum5 hlocal5 hczero⟩

theorem connected_rigid_placement
    (polygon : (f : Fin incidence.faces.length) → PolygonRegion (incidence.faces.getD f.val []))
    (point : Nat → Space) (chart : Fin incidence.faces.length → Plane →ᵃ[ℝ] Space)
    (hchart : ∀ f, ∀ v ∈ incidence.faces.getD f.val [], chart f ((polygon f).vertex v) = point v)
    (hinjective : Set.InjOn point (Finset.range incidence.vertices : Set Nat))
    (hspan : affineSpan ℝ (Set.range (fun i : Fin incidence.vertices => point i.val)) = ⊤)
    (hhull : ∀ f, FaceTriangleHull (geometryOfPolygons polygon) f
      (hull f 0) (hull f 1) (hull f 2))
    (hmeet : chart 7 '' (polygon 7).region ∩ chart 3 '' (polygon 3).region ⊆
      segment ℝ (point 0) (point 3)) :
    ∃ w ∈ residual26.alternatives, ∃ ht : IsSupportTrail incidence
        (augmentTable table assignment w.extra) (List.replicate table.length 0) w.trail,
      ∃ place : Fin w.trail.length → Plane → Plane,
        IsRotationSystem incidence residual26_rotations ∧ NoninterlacingTrail residual26_rotations w.trail ∧
        IsRigidTrailPlacement ht (geometryOfPolygons polygon) place ∧
        IsConnected (⋃ i, place i '' (polygon (trailFace ht i)).region) := by
  apply alternative_trails_connected_rigid_placement table assignment residual26.alternatives
    alternatives_noncrossing (geometryOfPolygons polygon) (by decide +kernel)
    (models_supported _ hhull) (by decide +kernel)
  · intro f
    change IsConnected (polygon f).region
    rw [← (polygon f).closure_interior]
    exact (polygon f).interior_connected.closure
  · exact extra_supported polygon point chart hchart hinjective hspan hhull hmeet

end Ununfoldability.Vertex.Minima.Residual057

end
