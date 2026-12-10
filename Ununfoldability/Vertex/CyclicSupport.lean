module

public import Ununfoldability.Vertex.AntipodalCrossing
public import Ununfoldability.Vertex.Minima.GeometricModel
public import Mathlib.Data.List.Nodup

@[expose] public section

noncomputable section

/-!
# Boundary-ordered hull diagonals give the certificate's cyclic support models

This module replaces an assumption about antipodal-pair alternation by a
purely geometric boundary-order condition: four actual extreme vertices,
listed in their original face order, have intersecting open diagonals.
Actual strict support functionals rule out both competing pairings. A
four-label permutation argument then identifies the certificate's two
diagonal pairs, including their original labels.

The geometric boundary-order condition still needs to be derived from a
formal simple-polygon model. It contains no support-model index, checker
predicate, or unfolding assertion. All statements here are uncompiled.
-/

namespace Ununfoldability.Vertex

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Strict supporting extrema are actual extreme points of the full hull. -/
theorem StrictAntipodalPair.endpoints_extreme {s : Set E} {a b : E}
    (h : StrictAntipodalPair s a b) :
    a ∈ (convexHull ℝ s).extremePoints ℝ ∧
      b ∈ (convexHull ℝ s).extremePoints ℝ := by
  obtain ⟨ha, hb, _, L, _, hmax, hmin⟩ := h
  exact ⟨mem_extremePoints_of_strict_maximum (subset_convexHull ℝ s ha) L hmax,
    mem_extremePoints_of_strict_minimum (subset_convexHull ℝ s hb) L hmin⟩

namespace Minima

/-- The geometric hull-order fact needed from a simple polygon: every
four-element boundary subsequence of actual hull vertices has intersecting
open diagonals. Face-cycle simplicity and coordinate injectivity are kept
as separate concrete hypotheses. -/
def ExtremeBoundaryDiagonals {g : Incidence} (geom : FaceGeometry g)
    (f : Fin g.faces.length) : Prop :=
  ∀ a b c d : Nat, [a, b, c, d].Sublist (g.faces.getD f.val []) →
    (∀ v ∈ [a, b, c, d], geom.vertex f v ∈
      (convexHull ℝ (faceVertices geom f : Set Plane)).extremePoints ℝ) →
    (openSegment ℝ (geom.vertex f a) (geom.vertex f c) ∩
      openSegment ℝ (geom.vertex f b) (geom.vertex f d)).Nonempty

/-- The only strict pairing on a four-vertex boundary subsequence with
intersecting diagonals is its diagonal pairing. Filtering the original
cycle constructs that subsequence without guessing its cyclic order. -/
theorem antipodalPairsAlternate_of_extremeBoundaryDiagonals
    {g : Incidence} (geom : FaceGeometry g) (f : Fin g.faces.length)
    (hnodup : (g.faces.getD f.val []).Nodup)
    (hinj : Set.InjOn (geom.vertex f)
      ((g.faces.getD f.val []).toFinset : Set Nat))
    (hdiagonals : ExtremeBoundaryDiagonals geom f) :
    AntipodalPairsAlternate geom f := by
  intro a ha b hb c hc d hd hp hq hac had hbc hbd
  have hab : a ≠ b := fun h => hp.2.2.1 (congrArg (geom.vertex f) h)
  have hcd : c ≠ d := fun h => hq.2.2.1 (congrArg (geom.vertex f) h)
  let labels : Finset Nat := {a, b, c, d}
  have hlabelsub : ∀ v ∈ labels, v ∈ g.faces.getD f.val [] := by
    intro v hv
    simp only [labels, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have hcard : labels.card = 4 := by
    simp [labels, hab, hac, had, hbc, hbd, hcd]
  have hlength : (hullInCycle (g.faces.getD f.val []) labels).length = 4 :=
    (hullInCycle_length _ labels hnodup hlabelsub).trans hcard
  obtain ⟨w, x, y, z, horder⟩ := List.length_eq_four.mp hlength
  have hsub : [w, x, y, z].Sublist (g.faces.getD f.val []) := by
    rw [← horder]
    exact List.filter_sublist
  have hset : [w, x, y, z].toFinset = labels := by
    rw [← horder]
    exact hullInCycle_toFinset _ labels hlabelsub
  have hmember (v : Nat) : v ∈ [w, x, y, z] ↔ v ∈ labels := by
    rw [← hset, List.mem_toFinset]
  have hquadNodup : [w, x, y, z].Nodup := hnodup.sublist hsub
  have hcoordsNodup :
      [geom.vertex f w, geom.vertex f x, geom.vertex f y, geom.vertex f z].Nodup := by
    have hm := List.Nodup.map_on (f := geom.vertex f)
      (fun u hu v hv heq => hinj
        (List.mem_toFinset.mpr (hsub.subset hu))
        (List.mem_toFinset.mpr (hsub.subset hv)) heq) hquadNodup
    simpa only [List.map_cons, List.map_nil] using hm
  have hcoords : geom.vertex f w ≠ geom.vertex f x ∧
      geom.vertex f w ≠ geom.vertex f y ∧ geom.vertex f w ≠ geom.vertex f z ∧
      geom.vertex f x ≠ geom.vertex f y ∧ geom.vertex f x ≠ geom.vertex f z ∧
      geom.vertex f y ≠ geom.vertex f z := by
    simpa [List.nodup_cons, and_assoc] using hcoordsNodup
  have hextreme : ∀ v ∈ labels, geom.vertex f v ∈
      (convexHull ℝ (faceVertices geom f : Set Plane)).extremePoints ℝ := by
    intro v hv
    simp only [labels, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact hp.endpoints_extreme.1
    · exact hp.endpoints_extreme.2
    · exact hq.endpoints_extreme.1
    · exact hq.endpoints_extreme.2
  have hcross := hdiagonals w x y z hsub
    (fun v hv => hextreme v ((hmember v).mp hv))
  have hnot := strict_pairs_not_adjacent_of_diagonal_intersection
    (s := (faceVertices geom f : Set Plane)) hcoords.1 hcoords.2.1
    hcoords.2.2.1 hcoords.2.2.2.1 hcoords.2.2.2.2.1 hcoords.2.2.2.2.2 hcross
  have hoptions (v : Nat) (hv : v ∈ [w, x, y, z]) :
      v = a ∨ v = b ∨ v = c ∨ v = d := by
    simpa only [labels, Finset.mem_insert, Finset.mem_singleton] using
      (hmember v).mp hv
  have hw := hoptions w (by simp)
  have hx := hoptions x (by simp)
  have hy := hoptions y (by simp)
  have hz := hoptions z (by simp)
  have hp' := hp.symm
  have hq' := hq.symm
  refine ⟨w, x, y, z, hsub, ?_⟩
  -- This is the finite permutation step. Duplicate choices contradict
  -- `hquadNodup`; the two adjacent pairings contradict `hnot`.
  rcases hw with rfl | rfl | rfl | rfl <;>
    rcases hx with rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl | rfl <;>
          simp_all [List.nodup_cons, orderedPair, min_comm, max_comm]

/-- A geometric hull-order condition now suffices to construct the full
realized model assignment, including its omitted-point semantics. -/
theorem exists_realized_assignment_of_extremeBoundaryDiagonals
    {g : Incidence} (geom : FaceGeometry g)
    (hnodup : ∀ f : Fin g.faces.length, (g.faces.getD f.val []).Nodup)
    (hinj : ∀ f : Fin g.faces.length, Set.InjOn (geom.vertex f)
      ((g.faces.getD f.val []).toFinset : Set Nat))
    (hface : ∀ f, geom.region f ⊆ convexHull ℝ (faceVertices geom f : Set Plane))
    (hdiagonals : ∀ f, ExtremeBoundaryDiagonals geom f) :
    ∃ a ∈ assignments g, ∀ f : Fin g.faces.length,
      FaceModelRealized geom f (selectedModel (modelTable g) a f.val) := by
  apply exists_realized_assignment_of_alternating_faces geom hnodup hface
  intro f
  exact antipodalPairsAlternate_of_extremeBoundaryDiagonals geom f
    (hnodup f) (hinj f) (hdiagonals f)

/-- Distinct spatial vertices force distinct original face coordinates
whenever the affine face charts agree with the original labels. -/
theorem faceCoordinates_injective_of_affine_charts {g : Incidence}
    (geom : FaceGeometry g) (point : Nat → Space)
    (chart : Fin g.faces.length → Plane →ᵃ[ℝ] Space)
    (hchart : ∀ f v, v ∈ g.faces.getD f.val [] → chart f (geom.vertex f v) = point v)
    (hbounded : ∀ f : Fin g.faces.length, ∀ v ∈ g.faces.getD f.val [], v < g.vertices)
    (hinjective : Set.InjOn point (Finset.range g.vertices : Set Nat)) :
    ∀ f : Fin g.faces.length, Set.InjOn (geom.vertex f)
      ((g.faces.getD f.val []).toFinset : Set Nat) := by
  intro f u hu v hv heq
  have hu' := List.mem_toFinset.mp hu
  have hv' := List.mem_toFinset.mp hv
  apply hinjective (Finset.mem_range.mpr (hbounded f u hu'))
    (Finset.mem_range.mpr (hbounded f v hv'))
  calc
    point u = chart f (geom.vertex f u) := (hchart f u hu').symm
    _ = chart f (geom.vertex f v) := congrArg (chart f) heq
    _ = point v := hchart f v hv'

/-- Geometry-to-certificate selection with the global-hull branch removed.
The geometric boundary-order condition replaces direct antipodal-pair
alternation; face-coordinate injectivity follows from the spatial charts.
The remaining corner and residual branches are not asserted to be closed. -/
theorem exists_supported_assignment_not_hullExcluded_of_boundary_diagonals
    {g : Incidence} (geom : FaceGeometry g)
    (hnodup : ∀ f : Fin g.faces.length, (g.faces.getD f.val []).Nodup)
    (hface : ∀ f, geom.region f ⊆ convexHull ℝ (faceVertices geom f : Set Plane))
    (hdiagonals : ∀ f, ExtremeBoundaryDiagonals geom f)
    (point : Nat → Space) (chart : Fin g.faces.length → Plane →ᵃ[ℝ] Space)
    (hchart : ∀ f v, v ∈ g.faces.getD f.val [] → chart f (geom.vertex f v) = point v)
    (hbounded : ∀ f : Fin g.faces.length, ∀ v ∈ g.faces.getD f.val [], v < g.vertices)
    (hinjective : Set.InjOn point (Finset.range g.vertices : Set Nat))
    (hspan : affineSpan ℝ (point '' (Finset.range g.vertices : Set Nat)) = ⊤) :
    ∃ a ∈ assignments g, ModelsGeometricallySupported geom (modelTable g) a ∧
      LocalHullOmissions g (modelTable g) a point ∧
      ¬ HullExcluded g (modelTable g) a := by
  have hinj := faceCoordinates_injective_of_affine_charts geom point chart
    hchart hbounded hinjective
  apply exists_supported_assignment_not_hullExcluded_of_affine_charts
    geom hnodup hface (fun f =>
      antipodalPairsAlternate_of_extremeBoundaryDiagonals geom f
        (hnodup f) (hinj f) (hdiagonals f)) point chart hchart hbounded hinjective hspan

end Minima

end Ununfoldability.Vertex

end
