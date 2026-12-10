module

public import Ununfoldability.Vertex.PlanarSupport

@[expose] public section

noncomputable section

/-!
# Weak support pairs supplied by a triangular hull side

A point on the side `ab` of a nondegenerate triangle `abc` and the opposite
vertex `c` form a positive-width weak support pair. The functional is an
explicit signed perpendicular to `ab`. Its bounds hold on the whole hull,
so they hold for an intact nonconvex face with that triangular hull.

This supplies the geometric implication needed after a residual
affine-height proof forces a third barycentric coefficient to vanish.
-/

namespace Ununfoldability.Vertex

open Set

def planarSideFunctional (a b : ℝ × ℝ) : StrongDual ℝ (ℝ × ℝ) :=
  (-(b.2 - a.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (b.1 - a.1) • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem planarSideFunctional_equal (a b : ℝ × ℝ) :
    planarSideFunctional a b a = planarSideFunctional a b b := by
  simp [planarSideFunctional]
  ring

theorem planarSideFunctional_height (a b c : ℝ × ℝ) :
    planarSideFunctional a b c - planarSideFunctional a b a = planarArea a b c := by
  simp [planarSideFunctional, planarArea]
  ring

theorem exists_triangle_side_functional {a b c : ℝ × ℝ}
    (harea : planarArea a b c ≠ 0) :
    ∃ f : StrongDual ℝ (ℝ × ℝ), f a = f b ∧ f a < f c := by
  have hequal := planarSideFunctional_equal a b
  have hheight := planarSideFunctional_height a b c
  rcases lt_or_gt_of_ne harea with hnegative | hpositive
  · refine ⟨-(planarSideFunctional a b), ?_, ?_⟩
    · simpa only [neg_apply] using congrArg Neg.neg hequal
    · simp only [neg_apply]
      linarith
  · exact ⟨planarSideFunctional a b, hequal, by linarith⟩

/-- An actual hull-side point supplies a nonzero, positive-width supporting
functional. The entire hull is contained in the resulting closed slab. -/
theorem exists_weak_support_of_triangle_side {a b c v : ℝ × ℝ}
    (harea : planarArea a b c ≠ 0)
    (hv : v ∈ convexHull ℝ ({a, b} : Set (ℝ × ℝ))) :
    ∃ f : StrongDual ℝ (ℝ × ℝ), f ≠ 0 ∧ f v < f c ∧
      ∀ x ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)),
        f v ≤ f x ∧ f x ≤ f c := by
  obtain ⟨f, hequal, hwidth⟩ := exists_triangle_side_functional harea
  have hvheight : f v = f a := by
    have hconvex : Convex ℝ {x : ℝ × ℝ | f x = f a} :=
      convex_hyperplane f.toLinearMap.isLinear (f a)
    apply convexHull_min (t := {x : ℝ × ℝ | f x = f a}) ?_ hconvex hv
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rfl
    · exact hequal.symm
  have hslab : Convex ℝ {x : ℝ × ℝ | f a ≤ f x ∧ f x ≤ f c} :=
    (convex_halfSpace_ge f.toLinearMap.isLinear (f a)).inter
      (convex_halfSpace_le f.toLinearMap.isLinear (f c))
  have hvertices : ({a, b, c} : Set (ℝ × ℝ)) ⊆
      {x : ℝ × ℝ | f a ≤ f x ∧ f x ≤ f c} := by
    intro x hx
    change f a ≤ f x ∧ f x ≤ f c
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨le_rfl, hwidth.le⟩
    · simpa only [← hequal] using (show f a ≤ f a ∧ f a ≤ f c from ⟨le_rfl, hwidth.le⟩)
    · exact ⟨hwidth.le, le_rfl⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · intro hz
    simp [hz] at hwidth
  · simpa only [hvheight] using hwidth
  · intro x hx
    have hbounds : f a ≤ f x ∧ f x ≤ f c := convexHull_min hvertices hslab hx
    simpa only [hvheight] using hbounds

/-- The same support pair works for any intact face contained in the
triangle. Membership of the chosen ports in that face is supplied by the
face's vertex-incidence data, independently of these slab bounds. -/
theorem exists_weak_support_on_face_of_triangle_side
    {a b c v : ℝ × ℝ} {face : Set (ℝ × ℝ)}
    (harea : planarArea a b c ≠ 0)
    (hv : v ∈ convexHull ℝ ({a, b} : Set (ℝ × ℝ)))
    (hface : face ⊆ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ))) :
    ∃ f : StrongDual ℝ (ℝ × ℝ), f ≠ 0 ∧ f v < f c ∧
      ∀ x ∈ face, f v ≤ f x ∧ f x ≤ f c := by
  obtain ⟨f, hf, hwidth, hbounds⟩ := exists_weak_support_of_triangle_side harea hv
  exact ⟨f, hf, hwidth, fun x hx => hbounds x (hface hx)⟩

/-- A zero coefficient at the opposite hull vertex yields the actual weak
support functional. Nonnegative coefficients, including endpoint limits,
are sufficient; there is no strict-reflex assumption. -/
theorem exists_weak_support_of_zero_hull_coefficient
    {a b c v : ℝ × ℝ} {alpha beta gamma : ℝ}
    (harea : planarArea a b c ≠ 0)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta) (hgamma : gamma = 0)
    (hsum : alpha + beta + gamma = 1)
    (hpoint : v = alpha • a + beta • b + gamma • c) :
    ∃ f : StrongDual ℝ (ℝ × ℝ), f ≠ 0 ∧ f v < f c ∧
      ∀ x ∈ convexHull ℝ ({a, b, c} : Set (ℝ × ℝ)),
        f v ≤ f x ∧ f x ≤ f c := by
  apply exists_weak_support_of_triangle_side harea
  have hsum' : alpha + beta = 1 := by simpa [hgamma] using hsum
  have hpoint' : v = alpha • a + beta • b := by simpa [hgamma] using hpoint
  rw [hpoint']
  exact (convex_convexHull ℝ ({a, b} : Set (ℝ × ℝ)))
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
    halpha hbeta hsum'

end Ununfoldability.Vertex

end
