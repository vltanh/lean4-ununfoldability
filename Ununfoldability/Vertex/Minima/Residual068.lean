module

public import Ununfoldability.Vertex.Minima.TriangleBarycentric
public import Ununfoldability.Vertex.Minima.ResidualData

@[expose] public section

noncomputable section

/-!
# The actual geometric completion of residual `V9E15_068`

This module starts with the eight original intact faces, their simple
polygonal boundaries, their actual triangular hulls, and compatible affine
charts into a spatial realization. It extracts the strict coefficients from
boundary simplicity and the reference plane from the pentagonal face. Full
spatial affine span then forces one of the two additional support pairs in
the stored residual certificate.

The final theorem uses the literal stored completion trails and rotations.
No coefficient, height, proper reference plane, flat alternative, or
geometrically available extra pair is an input. The geometric hull row is
still explicit: assigning arbitrary polygons to the finite model catalogue
is a separate classification theorem. Uncompiled draft.
-/

namespace Ununfoldability.Vertex.Minima.Residual068

open Set
open ResidualData

abbrev incidence : Incidence := residual28.incidence

local instance : NeZero incidence.faces.length := ⟨by decide +kernel⟩

abbrev table : List (List Model) :=
  refinementTable incidence residual28.original

def assignment : Assignment := List.replicate incidence.faces.length 0

/-- The hulls of the literal residual row. The order places the two
bracketing endpoints first on each quadrilateral. -/
def hull : Fin incidence.faces.length → Fin 3 → Nat :=
  ![![0, 7, 8], ![1, 2, 4], ![2, 3, 4], ![0, 6, 7],
    ![1, 3, 2], ![1, 5, 4], ![6, 8, 7], ![5, 4, 3]]

/-- These actual triangle hulls interpret every pair in the selected
refinement row. Sorting the finite pair labels is independent of hull order. -/
theorem models_supported (geom : FaceGeometry incidence)
    (hhull : ∀ f : Fin incidence.faces.length,
      FaceTriangleHull geom f (hull f 0) (hull f 1) (hull f 2)) :
    ModelsGeometricallySupported geom table assignment := by
  have hpairs : ∀ f : Fin incidence.faces.length,
      (selectedModel table assignment f.val).pairs ⊆
        allPairs [hull f 0, hull f 1, hull f 2] := by
    decide +kernel
  intro f p hp
  exact (hhull f).pairs_supported p (hpairs f hp)

/-- The sole refinement assignment has the alternative-completion outcome
in the actual residual checker. This extracts the existing checked theorem. -/
theorem alternatives_valid :
    HasAlternativeTrails incidence table assignment residual28.alternatives := by
  have hchecked := residual28_checked
  unfold checkResidualEntry at hchecked
  obtain ⟨code, hcode, hvalid⟩ := checkResidualRows_sound residual28 table
    (assignmentsFor table) residual28.outcomes
    (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp hchecked).2).2
    assignment (by decide +kernel)
  have heq : code = 3 := by simpa only [residual28, List.mem_singleton] using hcode
  subst code
  exact hvalid

/-- Retain the actual noninterlacing property of each stored alternative,
including its original spatial vertex rotation system. -/
theorem alternatives_noncrossing :
    HasAlternativeTrailsWith
      (fun t => IsRotationSystem incidence residual28_rotations ∧
        NoninterlacingTrail residual28_rotations t)
      incidence table assignment residual28.alternatives := by
  have hr := (checkNoncrossingWitnesses_iff incidence residual28_rotations
    ⟨residual28.trails ++ residual28.alternatives.map Alternative.trail⟩).mp
      residual28_noncrossing
  refine ⟨alternatives_valid.1, ?_⟩
  intro w hw
  refine ⟨alternatives_valid.2 w hw, hr.1, ?_⟩
  have hmem : w.trail ∈ residual28.trails ++
      residual28.alternatives.map Alternative.trail :=
    List.mem_append_right _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
  have hib : i < (⟨residual28.trails ++ residual28.alternatives.map Alternative.trail⟩ :
      Array Trail).size := hi
  have ht := hr.2 i (List.mem_range.mpr hib)
  rw [← Array.getElem_eq_getD (h := hib) []] at ht
  change NoninterlacingTrail residual28_rotations
    ((residual28.trails ++ residual28.alternatives.map Alternative.trail)[i]) at ht
  simpa only [heq] using ht

/-- The residual's geometric disjunction follows from the original simple
boundaries and compatible spatial positions. The coefficients and the
proper reference plane are constructed inside the proof. -/
theorem supported_pair_alternative
    (geom : FaceGeometry incidence)
    (hboundary : ∀ f : Fin incidence.faces.length,
      SimplePolygonBoundary (incidence.faces.getD f.val []) (geom.vertex f))
    (point : Nat → Space)
    (chart : Fin incidence.faces.length → Plane →ᵃ[ℝ] Space)
    (hchart : ∀ f : Fin incidence.faces.length, ∀ v ∈ incidence.faces.getD f.val [],
      chart f (geom.vertex f v) = point v)
    (hspan : affineSpan ℝ (Set.range (fun i : Fin incidence.vertices => point i.val)) = ⊤)
    (hhull : ∀ f : Fin incidence.faces.length,
      FaceTriangleHull geom f (hull f 0) (hull f 1) (hull f 2)) :
    GeometricSupportPair geom 3 5 7 ∨ GeometricSupportPair geom 4 8 2 := by
  have havoid := vertexAvoidsNonincidentEdges_of_simple_boundary geom hboundary
  have h3 : FaceTriangleHull geom 3 0 6 7 := hhull 3
  have h4 : FaceTriangleHull geom 4 1 3 2 := hhull 4
  have h5 : FaceTriangleHull geom 5 1 5 4 := hhull 5
  have h6 : FaceTriangleHull geom 6 6 8 7 := hhull 6
  have h7 : FaceTriangleHull geom 7 5 4 3 := hhull 7
  obtain ⟨a, beta, alpha, ha, hbeta, halpha, hsum6, hlocal6⟩ :=
    h5.exists_strict_coefficients (v := 6) havoid
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨ell, b, c, hell, hb, hc, hsum5, hlocal5⟩ :=
    h3.exists_strict_coefficients (v := 5) havoid
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨d, f, e, hd, hf, he, hsum1, hlocal1⟩ :=
    h6.exists_strict_coefficients (v := 1) havoid
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨u, v, k, hu, hv, hk, hsum8, hlocal8⟩ :=
    h4.exists_strict_coefficients (v := 8) havoid
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hpoint6 := h5.spatial_equation point (chart 5) (hchart 5)
    (by decide +kernel) hsum6 hlocal6
  have hpoint5 := h3.spatial_equation point (chart 3) (hchart 3)
    (by decide +kernel) hsum5 hlocal5
  have hpoint1 := h6.spatial_equation point (chart 6) (hchart 6)
    (by decide +kernel) hsum1 hlocal1
  have hpoint8 := h4.spatial_equation point (chart 4) (hchart 4)
    (by decide +kernel) hsum8 hlocal8
  let reference : AffineSubspace ℝ Space := affineSpan ℝ ({point 5, point 4, point 3} : Set Space)
  have hreference : reference ≠ ⊤ := affineSpan_triangle_space_ne_top _ _ _
  have hne : (reference : Set Space).Nonempty :=
    ⟨point 5, mem_affineSpan ℝ (show point 5 ∈ ({point 5, point 4, point 3} : Set Space) by simp)⟩
  have hplane : ∀ i ∈ ([0, 3, 4, 5, 8] : List (Fin 9)), point i.val ∈ reference := by
    intro i hi
    have hiv : i.val ∈ incidence.faces.getD 7 [] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    exact convexHull_subset_affineSpan _
      (h7.spatial_mem point (chart 7) (hchart 7) hiv)
  have hflat : c = 0 ∨ k = 0 := by
    apply v068_flat_alternative_of_spatial_relations
      (fun i : Fin 9 => point i.val) hspan reference hne hreference hplane
      a alpha beta ell b c d e f u k v
      ha (by linarith) hb hc (by linarith) he
      (by linarith) hsum5 (by linarith) (by linarith)
    · simpa [add_comm, add_left_comm, add_assoc] using hpoint6
    · exact hpoint5
    · simpa [add_comm, add_left_comm, add_assoc] using hpoint1
    · simpa [add_comm, add_left_comm, add_assoc] using hpoint8
  let first : TriangularHullPort geom c := {
    face := 3
    port := 5
    opposite := 7
    sideStart := geom.vertex 3 0
    sideEnd := geom.vertex 3 6
    alpha := ell
    beta := b
    alpha_nonneg := hell.le
    beta_nonneg := hb.le
    sum_one := hsum5
    area_ne_zero := h3.area_ne_zero
    point_eq := hlocal5
    region_subset := h3.region_subset }
  let second : TriangularHullPort geom k := {
    face := 4
    port := 8
    opposite := 2
    sideStart := geom.vertex 4 1
    sideEnd := geom.vertex 4 3
    alpha := u
    beta := v
    alpha_nonneg := hu.le
    beta_nonneg := hv.le
    sum_one := hsum8
    area_ne_zero := h4.area_ne_zero
    point_eq := hlocal8
    region_subset := h4.region_subset }
  exact support_alternative_of_flat_coefficients first second hflat

/-- One of the literal additional-pair completion records is geometrically
available on the intact original face. -/
theorem extra_supported
    (geom : FaceGeometry incidence)
    (hboundary : ∀ f : Fin incidence.faces.length,
      SimplePolygonBoundary (incidence.faces.getD f.val []) (geom.vertex f))
    (point : Nat → Space)
    (chart : Fin incidence.faces.length → Plane →ᵃ[ℝ] Space)
    (hchart : ∀ f : Fin incidence.faces.length, ∀ v ∈ incidence.faces.getD f.val [],
      chart f (geom.vertex f v) = point v)
    (hspan : affineSpan ℝ (Set.range (fun i : Fin incidence.vertices => point i.val)) = ⊤)
    (hhull : ∀ f : Fin incidence.faces.length,
      FaceTriangleHull geom f (hull f 0) (hull f 1) (hull f 2)) :
    ∃ w ∈ residual28.alternatives, ∃ hf : w.extra.face < incidence.faces.length,
      GeometricSupportPair geom ⟨w.extra.face, hf⟩ w.extra.entry w.extra.exit := by
  rcases supported_pair_alternative geom hboundary point chart hchart hspan hhull with h | h
  · exact ⟨residual28.alternatives.getD 0 default, by decide +kernel,
      by decide +kernel, h⟩
  · exact ⟨residual28.alternatives.getD 1 default, by decide +kernel,
      by decide +kernel, h.symm⟩

/-- The actual `068` residual realization admits a connected rigid
placement along one of its stored noninterlacing completion trails.
All finite support pairs used in the trail are interpreted geometrically. -/
theorem connected_rigid_placement
    (geom : FaceGeometry incidence)
    (hboundary : ∀ f : Fin incidence.faces.length,
      SimplePolygonBoundary (incidence.faces.getD f.val []) (geom.vertex f))
    (point : Nat → Space)
    (chart : Fin incidence.faces.length → Plane →ᵃ[ℝ] Space)
    (hchart : ∀ f : Fin incidence.faces.length, ∀ v ∈ incidence.faces.getD f.val [],
      chart f (geom.vertex f v) = point v)
    (hspan : affineSpan ℝ (Set.range (fun i : Fin incidence.vertices => point i.val)) = ⊤)
    (hhull : ∀ f : Fin incidence.faces.length,
      FaceTriangleHull geom f (hull f 0) (hull f 1) (hull f 2))
    (hc : ∀ f, IsConnected (geom.region f)) :
    ∃ w ∈ residual28.alternatives,
      ∃ ht : IsSupportTrail incidence (augmentTable table assignment w.extra)
          (List.replicate table.length 0) w.trail,
        ∃ place : Fin w.trail.length → Plane → Plane,
          IsRotationSystem incidence residual28_rotations ∧
          NoninterlacingTrail residual28_rotations w.trail ∧
          IsRigidTrailPlacement ht geom place ∧
          IsConnected (⋃ i, place i '' geom.region (trailFace ht i)) := by
  apply alternative_trails_connected_rigid_placement table assignment
    residual28.alternatives alternatives_noncrossing geom (by decide +kernel)
    (models_supported geom hhull) (by decide +kernel) hc
  exact extra_supported geom hboundary point chart hchart hspan hhull

end Ununfoldability.Vertex.Minima.Residual068

end
