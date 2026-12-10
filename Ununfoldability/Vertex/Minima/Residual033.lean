module

public import Ununfoldability.Vertex.Minima.ResidualPolygonGeometry

@[expose] public section

noncomputable section

/-!
# The complementary-notch completion of residual `V9E15_033`

The original face intersection forces a strict complementary-notch
combination. The local coplanarity lemma then puts seven actual vertices
in one proper affine plane. Full spatial span forces one of the three
literal additional support pairs. Coefficients, the notch relation, and
the reference plane are all derived in the proof. Uncompiled draft.
-/

namespace Ununfoldability.Vertex.Minima.Residual033

open Set ResidualData

abbrev incidence : Incidence := residual25.incidence

local instance : NeZero incidence.faces.length := ⟨by decide +kernel⟩
abbrev table : List (List Model) := refinementTable incidence residual25.original
def assignment : Assignment := List.replicate incidence.faces.length 0

def hull : Fin incidence.faces.length → Fin 3 → Nat :=
  ![![0, 6, 7], ![0, 7, 8], ![1, 4, 5], ![2, 4, 5],
    ![3, 8, 0], ![1, 2, 4], ![3, 6, 0], ![8, 6, 7]]

theorem models_supported (geom : FaceGeometry incidence)
    (hhull : ∀ f, FaceTriangleHull geom f (hull f 0) (hull f 1) (hull f 2)) :
    ModelsGeometricallySupported geom table assignment := by
  have hpairs : ∀ f : Fin incidence.faces.length,
      (selectedModel table assignment f.val).pairs ⊆ allPairs [hull f 0, hull f 1, hull f 2] := by
    decide +kernel
  intro f p hp
  exact (hhull f).pairs_supported p (hpairs f hp)

theorem alternatives_valid : HasAlternativeTrails incidence table assignment residual25.alternatives := by
  have hchecked := residual25_checked
  unfold checkResidualEntry at hchecked
  obtain ⟨code, hcode, hvalid⟩ := checkResidualRows_sound residual25 table
    (assignmentsFor table) residual25.outcomes
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hchecked).2).2
    assignment (by decide +kernel)
  have heq : code = 3 := by simpa only [residual25, List.mem_singleton] using hcode
  subst code
  exact hvalid

theorem alternatives_noncrossing : HasAlternativeTrailsWith
    (fun t => IsRotationSystem incidence residual25_rotations ∧
      NoninterlacingTrail residual25_rotations t)
    incidence table assignment residual25.alternatives :=
  residual_alternatives_noncrossing residual25 residual25_rotations assignment
    alternatives_valid residual25_noncrossing

theorem extra_supported
    (polygon : (f : Fin incidence.faces.length) → PolygonRegion (incidence.faces.getD f.val []))
    (point : Nat → Space) (chart : Fin incidence.faces.length → Plane →ᵃ[ℝ] Space)
    (hchart : ∀ f, ∀ v ∈ incidence.faces.getD f.val [], chart f ((polygon f).vertex v) = point v)
    (hinjective : Set.InjOn point (Finset.range incidence.vertices : Set Nat))
    (hspan : affineSpan ℝ (Set.range (fun i : Fin incidence.vertices => point i.val)) = ⊤)
    (hhull : ∀ f, FaceTriangleHull (geometryOfPolygons polygon) f
      (hull f 0) (hull f 1) (hull f 2))
    (hmeet : chart 7 '' (polygon 7).region ∩ chart 4 '' (polygon 4).region ⊆
      segment ℝ (point 1) (point 8)) :
    ∃ w ∈ residual25.alternatives, ∃ hf : w.extra.face < incidence.faces.length,
      GeometricSupportPair (geometryOfPolygons polygon) ⟨w.extra.face, hf⟩
        w.extra.entry w.extra.exit := by
  let geom := geometryOfPolygons polygon
  have havoid := vertexAvoidsNonincidentEdges_of_simple_boundary geom
    (fun f => (polygon f).simple_boundary)
  have h4 : FaceTriangleHull geom 4 3 8 0 := hhull 4
  have h5 : FaceTriangleHull geom 5 1 2 4 := hhull 5
  have h6 : FaceTriangleHull geom 6 3 6 0 := hhull 6
  have h7 : FaceTriangleHull geom 7 8 6 7 := hhull 7
  obtain ⟨a1, b1, c1, ha1, hb1, hc1, hsum1, hlocal1⟩ :=
    h7.exists_strict_coefficients (v := 1) havoid
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨a5, b5, c5, ha5, hb5, hc5, hsum5, hlocal5⟩ :=
    h7.exists_strict_coefficients (v := 5) havoid
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases hc1zero : c1 = 0
  · exact ⟨residual25.alternatives.getD 1 default, by decide +kernel, by decide +kernel,
      h7.support_of_local_combination ha1.le hb1.le hsum1 hlocal1 hc1zero⟩
  by_cases hc5zero : c5 = 0
  · exact ⟨residual25.alternatives.getD 2 default, by decide +kernel, by decide +kernel,
      h7.support_of_local_combination ha5.le hb5.le hsum5 hlocal5 hc5zero⟩
  have hcorner : TriangularHullCorner (polygon 4) 1 := {
    before := 3
    after := 8
    third := 0
    neighbors := by decide +kernel
    third_mem := by decide +kernel
    omitted := by decide +kernel
    noncollinear := h4.area_ne_zero
    hull_containment := h4.region_subset }
  have hpointne : point 1 ≠ point 8 := by
    intro heq
    have hlabel := hinjective (by decide) (by decide) heq
    norm_num at hlabel
  obtain ⟨p, q, r, hp, hq, hr, hsumNotch, hlocalNotch⟩ :=
    pentagon_notch_coefficients_of_shared_triangular_corner (polygon 7) (polygon 4)
      8 1 5 6 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (pentagonFrontier_of_boundaryEdges (polygon 7) 8 1 5 6 7 (by decide +kernel))
      (by decide +kernel) h7.area_ne_zero h7.region_subset
      ⟨a1, b1, c1, ha1, hb1, lt_of_le_of_ne hc1 (Ne.symm hc1zero), hsum1, hlocal1⟩
      ⟨a5, b5, c5, ha5, hb5, lt_of_le_of_ne hc5 (Ne.symm hc5zero), hsum5, hlocal5⟩
      hcorner (by decide +kernel) (chart 7) (chart 4) (point 1) (point 8) hpointne
      (hchart 7 1 (by decide)) (hchart 7 8 (by decide))
      (hchart 4 1 (by decide)) (hchart 4 8 (by decide)) hmeet
  have hnotch : point 1 = p • point 8 + q • point 5 + r • point 6 := by
    have heq := affine_map_of_three_point_combination (chart 7) hsumNotch hlocalNotch
    simpa only [hchart 7 1 (by decide), hchart 7 8 (by decide),
      hchart 7 5 (by decide), hchart 7 6 (by decide)] using heq
  obtain ⟨s, t, u, hs, ht, hu, hsum65, hlocal65⟩ :=
    h6.exists_strict_coefficients (v := 5) havoid
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hpoint65 := h6.spatial_equation point (chart 6) (hchart 6) (by decide) hsum65 hlocal65
  have h1hull : point 1 ∈ convexHull ℝ ({point 3, point 0, point 8} : Set Space) := by
    have h := h4.spatial_mem point (chart 4) (hchart 4) (v := 1) (by decide)
    have he : ({point 3, point 0, point 8} : Set Space) = {point 3, point 8, point 0} := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rwa [he]
  have h1notch : point 1 ∈ convexHull ℝ ({point 8, point 6, point 5} : Set Space) := by
    apply mem_triangle_of_combination hp.le hr.le hq.le (by linarith)
    simpa only [add_comm, add_left_comm, add_assoc] using hnotch
  let reference : AffineSubspace ℝ Space := affineSpan ℝ ({point 3, point 0, point 8} : Set Space)
  have h6plane : point 6 ∈ reference := by
    apply local_coplanarity_of_triangle_hulls (a := point 3) (b := point 0)
      (c := point 8) (y := point 5) (x := point 1) (alpha := s) (beta := u) (delta := t)
      (by linarith) ht _ h1hull h1notch hpointne
    simpa only [add_comm, add_left_comm, add_assoc] using hpoint65
  have h0plane : point 0 ∈ reference := mem_affineSpan ℝ (by simp)
  have h3plane : point 3 ∈ reference := mem_affineSpan ℝ (by simp)
  have h8plane : point 8 ∈ reference := mem_affineSpan ℝ (by simp)
  have hF6 : convexHull ℝ ({point 3, point 6, point 0} : Set Space) ⊆ reference := by
    apply convexHull_min _ reference.convex
    rintro x (rfl | rfl | rfl)
    · exact h3plane
    · exact h6plane
    · exact h0plane
  have hplane : ∀ i ∈ ([0, 1, 2, 3, 5, 6, 8] : List (Fin 9)), point i.val ∈ reference := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0plane
    · exact convexHull_subset_affineSpan _ h1hull
    · exact hF6 (h6.spatial_mem point (chart 6) (hchart 6) (v := 2) (by decide))
    · exact h3plane
    · exact hF6 (h6.spatial_mem point (chart 6) (hchart 6) (v := 5) (by decide))
    · exact h6plane
    · exact h8plane
  obtain ⟨a3, b3, c3, ha3, hb3, hc3, hsum3, hlocal3⟩ :=
    h5.exists_strict_coefficients (v := 3) havoid
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hpoint3 := h5.spatial_equation point (chart 5) (hchart 5) (by decide) hsum3 hlocal3
  have hpoint1 := h7.spatial_equation point (chart 7) (hchart 7) (by decide) hsum1 hlocal1
  have hpoint5 := h7.spatial_equation point (chart 7) (hchart 7) (by decide) hsum5 hlocal5
  have hflat : c3 = 0 ∨ (c1 = 0 ∧ c5 = 0) := by
    apply v033_flat_alternative_of_spatial_relations (fun i : Fin 9 => point i.val)
      hspan reference ⟨point 0, h0plane⟩ (affineSpan_triangle_space_ne_top _ _ _) hplane
      a3 b3 c3 b1 a1 c1 b5 a5 c5 hsum3 (by linarith) (by linarith) hpoint3
    · change point 1 = b1 • point 6 + a1 • point 8 + c1 • point 7
      simpa only [add_comm, add_left_comm, add_assoc] using hpoint1
    · change point 5 = b5 • point 6 + a5 • point 8 + c5 • point 7
      simpa only [add_comm, add_left_comm, add_assoc] using hpoint5
  have hc3zero : c3 = 0 := hflat.resolve_right (fun h => hc1zero h.1)
  exact ⟨residual25.alternatives.getD 0 default, by decide +kernel, by decide +kernel,
    h5.support_of_local_combination ha3.le hb3.le hsum3 hlocal3 hc3zero⟩

theorem connected_rigid_placement
    (polygon : (f : Fin incidence.faces.length) → PolygonRegion (incidence.faces.getD f.val []))
    (point : Nat → Space) (chart : Fin incidence.faces.length → Plane →ᵃ[ℝ] Space)
    (hchart : ∀ f, ∀ v ∈ incidence.faces.getD f.val [], chart f ((polygon f).vertex v) = point v)
    (hinjective : Set.InjOn point (Finset.range incidence.vertices : Set Nat))
    (hspan : affineSpan ℝ (Set.range (fun i : Fin incidence.vertices => point i.val)) = ⊤)
    (hhull : ∀ f, FaceTriangleHull (geometryOfPolygons polygon) f
      (hull f 0) (hull f 1) (hull f 2))
    (hmeet : chart 7 '' (polygon 7).region ∩ chart 4 '' (polygon 4).region ⊆
      segment ℝ (point 1) (point 8)) :
    ∃ w ∈ residual25.alternatives, ∃ ht : IsSupportTrail incidence
        (augmentTable table assignment w.extra) (List.replicate table.length 0) w.trail,
      ∃ place : Fin w.trail.length → Plane → Plane,
        IsRotationSystem incidence residual25_rotations ∧ NoninterlacingTrail residual25_rotations w.trail ∧
        IsRigidTrailPlacement ht (geometryOfPolygons polygon) place ∧
        IsConnected (⋃ i, place i '' (polygon (trailFace ht i)).region) := by
  apply alternative_trails_connected_rigid_placement table assignment residual25.alternatives
    alternatives_noncrossing (geometryOfPolygons polygon) (by decide +kernel)
    (models_supported _ hhull) (by decide +kernel)
  · intro f
    change IsConnected (polygon f).region
    rw [← (polygon f).closure_interior]
    exact (polygon f).interior_connected.closure
  · exact extra_supported polygon point chart hchart hinjective hspan hhull hmeet

end Ununfoldability.Vertex.Minima.Residual033

end
