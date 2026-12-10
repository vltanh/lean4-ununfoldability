module

public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Tactic

@[expose] public section

/-!
# The global convex-hull cardinality exclusion

A finite full-dimensional point set in dimension `d` has at least `d+1`
extreme hull points. Consequently a list of points proved nonextreme can
omit at most `V-4` vertices in three dimensions. The full-dimensionality
hypothesis is an explicit geometric hypothesis; deriving it from an
embedded polyhedral sphere is a separate topological step.
-/

namespace Ununfoldability.Vertex.Minima

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For the convex hull of finitely many points, the closure in the
Krein-Milman theorem is unnecessary because the extreme points themselves
form a finite set. -/
theorem convexHull_extremePoints_of_finite {s : Set E} (hs : s.Finite) :
    convexHull ℝ ((convexHull ℝ s).extremePoints ℝ) = convexHull ℝ s := by
  have ht : ((convexHull ℝ s).extremePoints ℝ).Finite :=
    hs.subset extremePoints_convexHull_subset
  have hkm := closure_convexHull_extremePoints (hs.isCompact_convexHull ℝ)
    (convex_convexHull ℝ s)
  simpa only [(ht.isCompact_convexHull ℝ).isClosed.closure_eq] using hkm

/-- The actual extreme points, as a finite subset of the supplied vertices. -/
noncomputable def hullVertices (s : Finset E) : Finset E := by
  classical
  exact s.filter fun x => x ∈ (convexHull ℝ (s : Set E)).extremePoints ℝ

theorem coe_hullVertices (s : Finset E) :
    (hullVertices s : Set E) = (convexHull ℝ (s : Set E)).extremePoints ℝ := by
  classical
  ext x
  simp only [hullVertices, Finset.mem_coe, Finset.mem_filter]
  exact and_iff_right_of_imp (fun hx => extremePoints_convexHull_subset hx)

theorem affineSpan_hullVertices (s : Finset E) :
    affineSpan ℝ (hullVertices s : Set E) = affineSpan ℝ (s : Set E) := by
  rw [coe_hullVertices]
  have h := congrArg (affineSpan ℝ)
    (convexHull_extremePoints_of_finite s.finite_toSet)
  simpa only [affineSpan_convexHull] using h

/-- A full-dimensional finite point set needs at least `dim+1` actual
extreme points. -/
theorem finrank_lt_card_hullVertices (s : Finset E)
    (hspan : affineSpan ℝ (s : Set E) = ⊤) :
    Module.finrank ℝ E < (hullVertices s).card := by
  classical
  by_contra hn
  have hcard : (hullVertices s).card ≤ Module.finrank ℝ E := by omega
  have hencard : (hullVertices s : Set E).encard ≤ Module.finrank ℝ E := by
    simpa only [Set.encard_coe_eq_coe_finsetCard] using (Nat.cast_le.mpr hcard :
      ((hullVertices s).card : ℕ∞) ≤ (Module.finrank ℝ E : ℕ∞))
  have hnot := affineSpan_image_ne_top_of_encard_le_finrank ℝ
    (s := (hullVertices s : Set E)) hencard (id : E → E)
  apply hnot
  simpa only [Set.image_id] using (affineSpan_hullVertices s).trans hspan

/-- A set of certified nonextreme vertices cannot leave fewer than `dim+1`
possible global hull vertices. -/
theorem nonextreme_omission_card (s omitted : Finset E)
    (homitted : omitted ⊆ s)
    (hspan : affineSpan ℝ (s : Set E) = ⊤)
    (hnonextreme : ∀ x ∈ omitted,
      x ∉ (convexHull ℝ (s : Set E)).extremePoints ℝ) :
    omitted.card + (Module.finrank ℝ E + 1) ≤ s.card := by
  classical
  have hsub : hullVertices s ⊆ s \ omitted := by
    intro x hx
    have hx' : x ∈ s ∧ x ∈ (convexHull ℝ (s : Set E)).extremePoints ℝ := by
      simpa only [hullVertices, Finset.mem_filter] using hx
    exact Finset.mem_sdiff.mpr ⟨hx'.1, fun ho => hnonextreme x ho hx'.2⟩
  have hdim := finrank_lt_card_hullVertices s hspan
  have hle := Finset.card_le_card hsub
  have hcount := Finset.card_sdiff_add_card_eq_card homitted
  omega

/-- The four-global-hull-vertices rule used by the support checker. -/
theorem nonextreme_omission_card_three
    (s omitted : Finset (Fin 3 → ℝ))
    (homitted : omitted ⊆ s)
    (hspan : affineSpan ℝ (s : Set (Fin 3 → ℝ)) = ⊤)
    (hnonextreme : ∀ x ∈ omitted,
      x ∉ (convexHull ℝ (s : Set (Fin 3 → ℝ))).extremePoints ℝ) :
    omitted.card + 4 ≤ s.card := by
  simpa using nonextreme_omission_card s omitted homitted hspan hnonextreme

/-- Indexed form for a polyhedron's distinct spatial vertices. The
conclusion counts original vertex labels, as the finite support checker
does. -/
theorem indexed_nonextreme_omission_card_three {n : ℕ}
    (point : Fin n → (Fin 3 → ℝ)) (hinjective : Function.Injective point)
    (omitted : Finset (Fin n))
    (hspan : affineSpan ℝ (Set.range point) = ⊤)
    (hnonextreme : ∀ v ∈ omitted,
      point v ∉ (convexHull ℝ (Set.range point)).extremePoints ℝ) :
    omitted.card + 4 ≤ n := by
  classical
  have hrange : ((Finset.univ.image point : Finset (Fin 3 → ℝ)) :
      Set (Fin 3 → ℝ)) = Set.range point := by simp
  have hsubset : omitted.image point ⊆ Finset.univ.image point :=
    Finset.image_subset_image (Finset.subset_univ omitted)
  have h := nonextreme_omission_card_three (Finset.univ.image point)
    (omitted.image point) hsubset (by simpa only [hrange] using hspan) ?_
  · simpa only [Finset.card_image_of_injective _ hinjective,
      Finset.card_univ, Fintype.card_fin] using h
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    simpa only [hrange] using hnonextreme v hv

end Ununfoldability.Vertex.Minima
