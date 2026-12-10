module

public import Ununfoldability.Vertex.SupportCompleteness
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

@[expose] public section

noncomputable section

/-!
# Actual support functionals rule out a separated pairing

The conservative four-port model needs two antipodal pairs to alternate in
the original polygon's boundary order. The numerical contradiction in
`incompatible_separated_strict_pairs` previously had no geometric bridge.
Here its scalar inputs are derived from actual support functionals and an
intersection of the other two diagonals.

For four distinct points, a strict pairing `ab, cd` is incompatible with an
intersection of the open segments `ac, bd`, and also with an intersection
of `ad, bc`. Consequently, once a four-vertex boundary subset is known to
have intersecting diagonals, its only possible strict pairing is its pair
of diagonals. The separate theorem relating a simple polygon's boundary
order to its extreme-point order is still required.

This file is an uncompiled proof draft.
-/

namespace Ununfoldability.Vertex

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normalize an actual strict support direction to an affine map with
values zero and one at the ordered endpoints. Every other hull point has
strictly intermediate value. The map is constructed, not assumed. -/
theorem StrictAntipodalPair.exists_normalized_affine
    {s : Set E} {a b : E} (h : StrictAntipodalPair s a b) :
    ∃ f : E →ᵃ[ℝ] ℝ, f a = 0 ∧ f b = 1 ∧
      ∀ x ∈ convexHull ℝ s, x ≠ a → x ≠ b → 0 < f x ∧ f x < 1 := by
  obtain ⟨ha, hb, hab, L, _, hmax, hmin⟩ := h
  have hwidth : 0 < L a - L b :=
    sub_pos.mpr (hmax b (subset_convexHull ℝ s hb) hab.symm)
  have hwidth_ne : L a - L b ≠ 0 := ne_of_gt hwidth
  let f : E →ᵃ[ℝ] ℝ := (L a - L b)⁻¹ •
    (AffineMap.const ℝ E (L a) - L.toLinearMap.toAffineMap)
  have hvalue (x : E) : f x = (L a - L x) / (L a - L b) := by
    simp [f, div_eq_mul_inv, mul_comm]
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [hvalue]
    simp
  · rw [hvalue, div_self hwidth_ne]
  · intro x hx hxa hxb
    rw [hvalue]
    exact ⟨div_pos (sub_pos.mpr (hmax x hx hxa)) hwidth,
      (div_lt_one hwidth).mpr (sub_lt_sub_left (hmin x hx hxb) (L a))⟩

/-- The geometric form of the support-functional contradiction. If `ab`
and `cd` are disjoint strict pairs, an interior point of `ac` cannot be an
interior point of `bd`. This works in any real normed space. -/
theorem StrictAntipodalPair.incompatible_cross_combination
    {s : Set E} {a b c d : E}
    (hab : StrictAntipodalPair s a b) (hcd : StrictAntipodalPair s c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    {lam mu : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1)
    (hm0 : 0 < mu) (hm1 : mu < 1)
    (hpoint : lam • a + (1 - lam) • c = mu • b + (1 - mu) • d) :
    False := by
  obtain ⟨f, hfa, hfb, hf⟩ := hab.exists_normalized_affine
  obtain ⟨g, hgc, hgd, hg⟩ := hcd.exists_normalized_affine
  have hfc := hf c (subset_convexHull ℝ s hcd.1) hac.symm hbc.symm
  have hfd := hf d (subset_convexHull ℝ s hcd.2.1) had.symm hbd.symm
  have hga := hg a (subset_convexHull ℝ s hab.1) hac had
  have hgb := hg b (subset_convexHull ℝ s hab.2.1) hbc hbd
  have heqf : (1 - lam) * f c = mu + (1 - mu) * f d := by
    have heq := congrArg f hpoint
    rw [Convex.combo_affine_apply (show lam + (1 - lam) = 1 by ring),
      Convex.combo_affine_apply (show mu + (1 - mu) = 1 by ring)] at heq
    simpa only [smul_eq_mul, hfa, hfb, mul_zero, zero_add, mul_one] using heq
  have heqg : lam * g a = mu * g b + (1 - mu) := by
    have heq := congrArg g hpoint
    rw [Convex.combo_affine_apply (show lam + (1 - lam) = 1 by ring),
      Convex.combo_affine_apply (show mu + (1 - mu) = 1 by ring)] at heq
    simpa only [smul_eq_mul, hgc, hgd, mul_zero, add_zero, mul_one] using heq
  exact incompatible_separated_strict_pairs hl0 hl1 hm0 hm1
    hfc.1 hfc.2 hfd.1 hfd.2 hga.1 hga.2 hgb.1 hgb.2 heqf heqg

/-- Two disjoint strict support pairs exclude a crossing of the two
oppositely matched segments. The intersection coefficients are extracted
from actual open-segment membership. -/
theorem StrictAntipodalPair.disjoint_cross_segments
    {s : Set E} {a b c d : E}
    (hab : StrictAntipodalPair s a b) (hcd : StrictAntipodalPair s c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Disjoint (openSegment ℝ a c) (openSegment ℝ b d) := by
  apply Set.disjoint_left.mpr
  intro x hxac hxbd
  obtain ⟨lam, lam', hl0, hl'0, hlsum, hlpoint⟩ := hxac
  obtain ⟨mu, mu', hm0, hm'0, hmsum, hmpoint⟩ := hxbd
  have hl' : lam' = 1 - lam := by linarith
  have hm' : mu' = 1 - mu := by linarith
  have hpoint : lam • a + (1 - lam) • c = mu • b + (1 - mu) • d := by
    simpa only [hl', hm'] using hlpoint.trans hmpoint.symm
  exact hab.incompatible_cross_combination hcd hac had hbc hbd
    hl0 (by linarith) hm0 (by linarith) hpoint

/-- Reversing the second strict pair excludes the other competing
pairing as well. -/
theorem StrictAntipodalPair.disjoint_other_cross_segments
    {s : Set E} {a b c d : E}
    (hab : StrictAntipodalPair s a b) (hcd : StrictAntipodalPair s c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Disjoint (openSegment ℝ a d) (openSegment ℝ b c) :=
  hab.disjoint_cross_segments hcd.symm had hac hbd hbc

/-- On a four-point subset with an actual diagonal intersection, both
nonalternating strict pairings are impossible. This is the geometric input
needed after the polygon boundary/hull-order correspondence. -/
theorem strict_pairs_not_adjacent_of_diagonal_intersection
    {s : Set E} {a b c d : E}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcross : (openSegment ℝ a c ∩ openSegment ℝ b d).Nonempty) :
    ¬ (StrictAntipodalPair s a b ∧ StrictAntipodalPair s c d) ∧
      ¬ (StrictAntipodalPair s a d ∧ StrictAntipodalPair s b c) := by
  obtain ⟨x, hxac, hxbd⟩ := hcross
  constructor
  · rintro ⟨hp, hq⟩
    exact (Set.disjoint_left.mp (hp.disjoint_cross_segments hq hac had hbc hbd))
      hxac hxbd
  · rintro ⟨hp, hq⟩
    have hd := hp.disjoint_other_cross_segments hq hab hac hbd.symm hcd.symm
    exact (Set.disjoint_left.mp hd) hxac
      (by simpa only [openSegment_symm ℝ d b] using hxbd)

end Ununfoldability.Vertex

end
