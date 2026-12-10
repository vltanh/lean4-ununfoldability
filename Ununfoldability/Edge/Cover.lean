module

public import Ununfoldability.Edge.Interval

@[expose] public section

/-!
# A finite interval cover, with a real soundness theorem

The checker permits touching closed endpoints. Its conclusion quantifies over
every real parameter, rather than a finite sample of parameters.
-/

namespace Ununfoldability.Cover

open Ununfoldability.Interval

def covers : List Box → ℚ → ℚ → Bool
  | [], lo, hi => decide (hi < lo)
  | box :: rest, lo, hi =>
      decide (box.lo ≤ lo) &&
        (decide (hi ≤ box.hi) || covers rest box.hi hi)

theorem covers_sound {boxes : List Box} {lo hi : ℚ} {r : ℝ}
    (hcheck : covers boxes lo hi = true)
    (hlo : (lo : ℝ) ≤ r) (hhi : r ≤ (hi : ℝ)) :
    ∃ box ∈ boxes, Contains box r := by
  induction boxes generalizing lo with
  | nil =>
      have hbad : hi < lo := of_decide_eq_true hcheck
      have hbad' : (hi : ℝ) < (lo : ℝ) := by exact_mod_cast hbad
      exact False.elim ((not_lt_of_ge (hlo.trans hhi)) hbad')
  | cons box rest ih =>
      change (decide (box.lo ≤ lo) &&
        (decide (hi ≤ box.hi) || covers rest box.hi hi)) = true at hcheck
      have hc := Bool.and_eq_true_iff.mp hcheck
      have hleft : box.lo ≤ lo := of_decide_eq_true hc.1
      have hleft' : (box.lo : ℝ) ≤ r := by
        have h : (box.lo : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hleft
        exact h.trans hlo
      rcases Bool.or_eq_true_iff.mp hc.2 with hlast | hrest
      · have hlast' : hi ≤ box.hi := of_decide_eq_true hlast
        have hright : r ≤ (box.hi : ℝ) := by
          have h : (hi : ℝ) ≤ (box.hi : ℝ) := by exact_mod_cast hlast'
          exact hhi.trans h
        exact ⟨box, List.mem_cons_self, hleft', hright⟩
      · by_cases hr : r ≤ (box.hi : ℝ)
        · exact ⟨box, List.mem_cons_self, hleft', hr⟩
        · obtain ⟨found, hmem, hcontains⟩ :=
            ih hrest (le_of_lt (lt_of_not_ge hr))
          exact ⟨found, List.mem_cons_of_mem box hmem, hcontains⟩

end Ununfoldability.Cover
