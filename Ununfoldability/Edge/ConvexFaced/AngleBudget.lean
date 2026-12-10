module

public import Mathlib

@[expose] public section

/-!
# An angle budget for a restricted local obstruction

This is an uncompiled draft. Angles are normalized by division by `pi`.
The finite geometric enumeration is separate from this module: no enumeration
result, surface minimum, or existence of an unfolding is assumed or asserted.

`negative` vertices have total angle greater than 2. At a `strong` vertex,
four incident corners have every three-corner sum greater than 2; summing those
four inequalities gives total angle greater than 8/3.

The theorem below assumes the actual total-angle identity explicitly. It proves
the resulting weighted count inequality, which excludes most of the finite
combinatorial patterns before any rational certificate is needed.
-/

namespace Ununfoldability.Edge.ConvexFaced

open scoped BigOperators

/-- Four strict three-corner inequalities force the stronger angle budget. -/
theorem strong_of_three_corner_sectors (a b c d : ℝ)
    (habc : 2 < a + b + c) (habd : 2 < a + b + d)
    (hacd : 2 < a + c + d) (hbcd : 2 < b + c + d) :
    (8 : ℝ) / 3 < a + b + c + d := by
  linarith

private theorem sum_membership_constant {ι : Type*} [Fintype ι]
    [DecidableEq ι] (s : Finset ι) (c : ℝ) :
    (∑ v : ι, if v ∈ s then c else 0) = (s.card : ℝ) * c := by
  classical
  have hsub : (∑ v ∈ s, if v ∈ s then c else 0) =
      ∑ v : ι, if v ∈ s then c else 0 := by
    apply Finset.sum_subset (Finset.subset_univ s)
    intro v _ hv
    simp [hv]
  calc
    (∑ v : ι, if v ∈ s then c else 0) =
        ∑ v ∈ s, if v ∈ s then c else 0 := hsub.symm
    _ = ∑ _v ∈ s, c := by
      apply Finset.sum_congr rfl
      intro v hv
      simp [hv]
    _ = (s.card : ℝ) * c := by simp [nsmul_eq_mul]

/-- The weighted contribution of the two classes is strictly below the actual
sum of all vertex angles. Positivity of every vertex angle also covers the case
where both selected classes are empty. -/
theorem weighted_angle_budget {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (negative strong : Finset ι)
    (hsub : strong ⊆ negative) (angle : ι → ℝ)
    (hpos : ∀ v, 0 < angle v)
    (hnegative : ∀ v ∈ negative, 2 < angle v)
    (hstrong : ∀ v ∈ strong, (8 : ℝ) / 3 < angle v) :
    2 * (negative.card : ℝ) + (2 : ℝ) / 3 * (strong.card : ℝ) <
      ∑ v : ι, angle v := by
  classical
  let weight (v : ι) : ℝ :=
    (if v ∈ negative then 2 else 0) +
    (if v ∈ strong then (2 : ℝ) / 3 else 0)
  have hpoint : ∀ v, weight v < angle v := by
    intro v
    by_cases hs : v ∈ strong
    · have hn : v ∈ negative := hsub hs
      dsimp [weight]
      rw [if_pos hn, if_pos hs]
      linarith [hstrong v hs]
    · by_cases hn : v ∈ negative
      · simpa [weight, hn, hs] using hnegative v hn
      · simpa [weight, hn, hs] using hpos v
  have hsum : (∑ v : ι, weight v) < ∑ v : ι, angle v := by
    apply Finset.sum_lt_sum
    · intro v _
      exact (hpoint v).le
    · obtain ⟨v⟩ := ‹Nonempty ι›
      exact ⟨v, Finset.mem_univ v, hpoint v⟩
  have hw : (∑ v : ι, weight v) =
      2 * (negative.card : ℝ) + (2 : ℝ) / 3 * (strong.card : ℝ) := by
    dsimp [weight]
    rw [Finset.sum_add_distrib, sum_membership_constant,
      sum_membership_constant]
    ring
  rw [hw] at hsum
  exact hsum

/-- For a spherical polygonal cellulation, the normalized total angle is
`2 * (V - 2)`. Under that explicit identity, the selected counts obey the
strict natural-number inequality used by the exact finite checker. -/
theorem count_angle_budget (V : ℕ) (hV : 4 ≤ V)
    (negative strong : Finset (Fin V)) (hsub : strong ⊆ negative)
    (angle : Fin V → ℝ) (hpos : ∀ v, 0 < angle v)
    (hnegative : ∀ v ∈ negative, 2 < angle v)
    (hstrong : ∀ v ∈ strong, (8 : ℝ) / 3 < angle v)
    (htotal : (∑ v : Fin V, angle v) = 2 * ((V : ℝ) - 2)) :
    3 * negative.card + strong.card < 3 * (V - 2) := by
  classical
  letI : Nonempty (Fin V) := ⟨⟨0, by omega⟩⟩
  have hbudget := weighted_angle_budget negative strong hsub angle
    hpos hnegative hstrong
  rw [htotal] at hbudget
  have hcast : ((V - 2 : ℕ) : ℝ) = (V : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ V)]
    norm_num
  have hreal : ((3 * negative.card + strong.card : ℕ) : ℝ) <
      ((3 * (V - 2) : ℕ) : ℝ) := by
    norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [hcast]
    linarith
  exact_mod_cast hreal

end Ununfoldability.Edge.ConvexFaced

end
