module

public import Ununfoldability.Vertex.SupportCompleteness
public import Ununfoldability.Vertex.Minima.HullCardinality
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases

@[expose] public section

noncomputable section

/-!
# Support pairs for the actual hull of an arbitrary finite planar vertex set

The input vertex set may contain interior points and flat boundary points.
Its full affine span supplies a noncollinear triple, and passing to its
actual extreme points preserves the convex hull. Thus the strict-support
construction applies without assuming that every original vertex is extreme.

No cyclic ordering of a simple polygon boundary is asserted here.
-/

namespace Ununfoldability.Vertex

open Set

private theorem area_zero_on_affineSpan_right {s : Set (ℝ × ℝ)} {a b x : ℝ × ℝ}
    (hz : ∀ c ∈ s, planarArea a b c = 0) (hx : x ∈ affineSpan ℝ s) :
    planarArea a b x = 0 := by
  refine affineSpan_induction (p := fun z => planarArea a b z = 0) hx hz ?_
  intro r u v w hu hv hw
  change planarArea a b (r • (u - v) + w) = 0
  have he : planarArea a b (r • (u - v) + w) =
      r * (planarArea a b u - planarArea a b v) + planarArea a b w := by
    dsimp [planarArea]
    ring
  rw [he, hu, hv, hw]
  ring

private theorem area_zero_on_affineSpan_middle {s : Set (ℝ × ℝ)} {a c x : ℝ × ℝ}
    (hz : ∀ b ∈ s, planarArea a b c = 0) (hx : x ∈ affineSpan ℝ s) :
    planarArea a x c = 0 := by
  refine affineSpan_induction (p := fun z => planarArea a z c = 0) hx hz ?_
  intro r u v w hu hv hw
  change planarArea a (r • (u - v) + w) c = 0
  have he : planarArea a (r • (u - v) + w) c =
      r * (planarArea a u c - planarArea a v c) + planarArea a w c := by
    dsimp [planarArea]
    ring
  rw [he, hu, hv, hw]
  ring

/-- Full planar affine span forces a noncollinear triple of actual input
points. Finiteness is not needed for this geometric implication. -/
theorem exists_noncollinear_triple_of_affineSpan_eq_top
    {s : Set (ℝ × ℝ)} (hspan : affineSpan ℝ s = ⊤) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, planarArea a b c ≠ 0 := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨a, ha⟩ := AffineSubspace.nonempty_of_affineSpan_eq_top
    ℝ (ℝ × ℝ) (ℝ × ℝ) hspan
  have hright (b : ℝ × ℝ) (hb : b ∈ s) (c : ℝ × ℝ) : planarArea a b c = 0 :=
    area_zero_on_affineSpan_right (hn a ha b hb) (by rw [hspan]; trivial)
  have hall (b c : ℝ × ℝ) : planarArea a b c = 0 :=
    area_zero_on_affineSpan_middle (fun z hz => hright z hz c) (by rw [hspan]; trivial)
  have hzero := hall (a.1 + 1, a.2) (a.1, a.2 + 1)
  have he : planarArea a (a.1 + 1, a.2) (a.1, a.2 + 1) = 1 := by
    unfold planarArea
    ring
  rw [he] at hzero
  norm_num at hzero

/-- Adding generators without enlarging the convex hull preserves a strict
support pair, including uniqueness over the whole hull. -/
theorem StrictAntipodalPair.of_convexHull_eq
    {s t : Set (ℝ × ℝ)} {a b : ℝ × ℝ}
    (h : StrictAntipodalPair s a b) (hst : s ⊆ t)
    (hhull : convexHull ℝ s = convexHull ℝ t) : StrictAntipodalPair t a b := by
  obtain ⟨ha, hb, hab, f, hf, hmax, hmin⟩ := h
  exact ⟨hst ha, hst hb, hab, f, hf,
    by simpa only [hhull] using hmax,
    by simpa only [hhull] using hmin⟩

/-- An arbitrary finite full-dimensional planar vertex set with at least
four actual extreme vertices has two disjoint strict support pairs. Interior
and flat original vertices impose no extra hypothesis. -/
theorem finite_planar_actual_hull_two_disjoint_strict_pairs
    (vertices : Finset (ℝ × ℝ))
    (hspan : affineSpan ℝ (vertices : Set (ℝ × ℝ)) = ⊤)
    (hcard : 4 ≤ (Minima.hullVertices vertices).card) :
    ∃ a ∈ vertices, ∃ b ∈ vertices, ∃ c ∈ vertices, ∃ d ∈ vertices,
      StrictAntipodalPair (vertices : Set (ℝ × ℝ)) a b ∧
      StrictAntipodalPair (vertices : Set (ℝ × ℝ)) c d ∧
      a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  let hull := Minima.hullVertices vertices
  have hhull : convexHull ℝ (hull : Set (ℝ × ℝ)) =
      convexHull ℝ (vertices : Set (ℝ × ℝ)) := by
    rw [Minima.coe_hullVertices]
    exact Minima.convexHull_extremePoints_of_finite vertices.finite_toSet
  have hsubset : (hull : Set (ℝ × ℝ)) ⊆ (vertices : Set (ℝ × ℝ)) := by
    intro x hx
    rw [Minima.coe_hullVertices] at hx
    exact extremePoints_convexHull_subset hx
  have hextreme : ∀ a ∈ (hull : Set (ℝ × ℝ)),
      a ∈ (convexHull ℝ (hull : Set (ℝ × ℝ))).extremePoints ℝ := by
    intro a ha
    rw [hhull]
    simpa only [hull, Minima.coe_hullVertices] using ha
  have hfull : affineSpan ℝ (hull : Set (ℝ × ℝ)) = ⊤ :=
    (Minima.affineSpan_hullVertices vertices).trans hspan
  have hsize : 4 ≤ (hull : Set (ℝ × ℝ)).ncard := by simpa using hcard
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hac, had, hbc, hbd⟩ :=
    finite_planar_noncollinear_set_two_disjoint_strict_pairs hull.finite_toSet hsize
      hextreme (exists_noncollinear_triple_of_affineSpan_eq_top hfull)
  exact ⟨a, hsubset ha, b, hsubset hb, c, hsubset hc, d, hsubset hd,
    hab.of_convexHull_eq hsubset hhull, hcd.of_convexHull_eq hsubset hhull,
    hac, had, hbc, hbd⟩

private theorem triangle_area_ne_zero_of_full_span {a b c : ℝ × ℝ}
    (hab : a ≠ b) (hspan : affineSpan ℝ ({a, b, c} : Set (ℝ × ℝ)) = ⊤) :
    planarArea a b c ≠ 0 := by
  intro hz
  have hvertices : ∀ x ∈ ({a, b, c} : Set (ℝ × ℝ)), planarArea a b x = 0 := by
    intro x hx
    rcases hx with rfl | rfl | rfl
    · unfold planarArea; ring
    · unfold planarArea; ring
    · exact hz
  have hall (x : ℝ × ℝ) : planarArea a b x = 0 :=
    area_zero_on_affineSpan_right hvertices (by rw [hspan]; trivial)
  have hx := hall (a.1 + 1, a.2)
  have hy := hall (a.1, a.2 + 1)
  apply hab
  apply Prod.ext
  · dsimp [planarArea] at hy
    nlinarith
  · dsimp [planarArea] at hx
    nlinarith

/-- When the actual hull has three vertices, all three pairs are strict
support pairs for the entire original vertex hull, including every omitted
interior or flat point. -/
theorem finite_planar_actual_triangle_all_pairs
    (vertices : Finset (ℝ × ℝ))
    (hspan : affineSpan ℝ (vertices : Set (ℝ × ℝ)) = ⊤)
    (hcard : (Minima.hullVertices vertices).card = 3) :
    ∃ a ∈ vertices, ∃ b ∈ vertices, ∃ c ∈ vertices,
      planarArea a b c ≠ 0 ∧ Minima.hullVertices vertices = {a, b, c} ∧
      StrictAntipodalPair (vertices : Set (ℝ × ℝ)) a b ∧
      StrictAntipodalPair (vertices : Set (ℝ × ℝ)) b c ∧
      StrictAntipodalPair (vertices : Set (ℝ × ℝ)) c a := by
  classical
  obtain ⟨a, b, c, hab, _, _, hset⟩ := Finset.card_eq_three.1 hcard
  have hcoe : (Minima.hullVertices vertices : Set (ℝ × ℝ)) = {a, b, c} := by
    simp only [hset, Finset.coe_insert, Finset.coe_singleton]
  have hfull : affineSpan ℝ ({a, b, c} : Set (ℝ × ℝ)) = ⊤ := by
    rw [← hcoe, Minima.affineSpan_hullVertices]
    exact hspan
  have harea := triangle_area_ne_zero_of_full_span hab hfull
  have hsubset : ({a, b, c} : Set (ℝ × ℝ)) ⊆ (vertices : Set (ℝ × ℝ)) := by
    rw [← hcoe, Minima.coe_hullVertices]
    exact extremePoints_convexHull_subset
  have hhull : convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)) =
      convexHull ℝ (vertices : Set (ℝ × ℝ)) := by
    rw [← hcoe, Minima.coe_hullVertices]
    exact Minima.convexHull_extremePoints_of_finite vertices.finite_toSet
  obtain ⟨hpab, hpbc, hpca⟩ := triangle_all_three_strict_support_pairs harea
  exact ⟨a, hsubset (by simp), b, hsubset (by simp), c, hsubset (by simp),
    harea, hset, hpab.of_convexHull_eq hsubset hhull,
    hpbc.of_convexHull_eq hsubset hhull, hpca.of_convexHull_eq hsubset hhull⟩

/-- Geometric completeness of the conservative support alternatives for an
arbitrary finite full-dimensional planar vertex set: its actual hull is a
triangle with all three pairs, or it supplies two disjoint strict pairs.
Converting the four endpoints to a cyclic polygon model is a separate step. -/
theorem finite_planar_support_dichotomy (vertices : Finset (ℝ × ℝ))
    (hspan : affineSpan ℝ (vertices : Set (ℝ × ℝ)) = ⊤) :
    (∃ a ∈ vertices, ∃ b ∈ vertices, ∃ c ∈ vertices,
      planarArea a b c ≠ 0 ∧ Minima.hullVertices vertices = {a, b, c} ∧
      StrictAntipodalPair (vertices : Set (ℝ × ℝ)) a b ∧
      StrictAntipodalPair (vertices : Set (ℝ × ℝ)) b c ∧
      StrictAntipodalPair (vertices : Set (ℝ × ℝ)) c a) ∨
    (∃ a ∈ vertices, ∃ b ∈ vertices, ∃ c ∈ vertices, ∃ d ∈ vertices,
      StrictAntipodalPair (vertices : Set (ℝ × ℝ)) a b ∧
      StrictAntipodalPair (vertices : Set (ℝ × ℝ)) c d ∧
      a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) := by
  have hmin : 2 < (Minima.hullVertices vertices).card := by
    simpa using Minima.finrank_lt_card_hullVertices vertices hspan
  by_cases hcard : 4 ≤ (Minima.hullVertices vertices).card
  · exact Or.inr (finite_planar_actual_hull_two_disjoint_strict_pairs vertices hspan hcard)
  · exact Or.inl (finite_planar_actual_triangle_all_pairs vertices hspan (by omega))

/-- Positive planar interior of the vertex hull supplies the full-dimensional
hypothesis in the geometric support dichotomy. -/
theorem finite_planar_support_dichotomy_of_interior
    (vertices : Finset (ℝ × ℝ))
    (hi : (interior (convexHull ℝ (vertices : Set (ℝ × ℝ)))).Nonempty) :
    (∃ a ∈ vertices, ∃ b ∈ vertices, ∃ c ∈ vertices,
      planarArea a b c ≠ 0 ∧ Minima.hullVertices vertices = {a, b, c} ∧
      StrictAntipodalPair (vertices : Set (ℝ × ℝ)) a b ∧
      StrictAntipodalPair (vertices : Set (ℝ × ℝ)) b c ∧
      StrictAntipodalPair (vertices : Set (ℝ × ℝ)) c a) ∨
    (∃ a ∈ vertices, ∃ b ∈ vertices, ∃ c ∈ vertices, ∃ d ∈ vertices,
      StrictAntipodalPair (vertices : Set (ℝ × ℝ)) a b ∧
      StrictAntipodalPair (vertices : Set (ℝ × ℝ)) c d ∧
      a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) :=
  finite_planar_support_dichotomy vertices (affineSpan_eq_top_of_nonempty_interior hi)

end Ununfoldability.Vertex

end
