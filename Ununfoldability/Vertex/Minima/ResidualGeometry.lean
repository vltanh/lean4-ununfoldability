module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Affine-height arguments for the residual support configurations

These are the algebraic implications used in
`docs/proof/vertex/count-minima-residuals.md`, Sections 1 and 5, and
`count-minima-audit.md`, Section 2A. A height is the value of an affine
functional vanishing on a specified face plane. All premises below are
explicit scalar equations and inequalities; none assumes unfoldability.

The theorems do not identify a scalar coefficient with a polygon corner or
with an actual weak support pair. Those identifications require the separate
geometric facts about simple polygons, shared edges, and face hulls. In
particular, this file alone is not the nine-vertex unfolding theorem.
-/

namespace Ununfoldability.Vertex.Minima

/-- A finite system of strict scalar contractions cannot sustain a nonzero
height. This is the maximum principle in the three-pentagon notch proof. -/
theorem strict_contraction_heights_zero {ι : Type*} [Fintype ι]
    (height : ι → ℝ) (next : ι → ι) (weight : ι → ℝ)
    (hweight : ∀ i, 0 ≤ weight i ∧ weight i < 1)
    (hrelation : ∀ i, height i = weight i * height (next i)) :
    ∀ i, height i = 0 := by
  classical
  intro i
  let : Nonempty ι := ⟨i⟩
  obtain ⟨m, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun j => |height j|) Finset.univ_nonempty
  have hmzero : |height m| = 0 := by
    by_contra hm
    have hmpos : 0 < |height m| :=
      lt_of_le_of_ne (abs_nonneg _) (Ne.symm hm)
    have hnext : |height (next m)| ≤ |height m| :=
      hmax (next m) (Finset.mem_univ _)
    have hrec : |height m| = weight m * |height (next m)| := by
      rw [hrelation m, abs_mul, abs_of_nonneg (hweight m).1]
    have hbound := mul_le_mul_of_nonneg_left hnext (hweight m).1
    have hstrict := mul_pos (sub_pos.mpr (hweight m).2) hmpos
    nlinarith
  have hi := hmax i (Finset.mem_univ _)
  have hizero : |height i| = 0 := by
    exact le_antisymm (hmzero ▸ hi) (abs_nonneg _)
  exact abs_eq_zero.mp hizero

/-- In a band of complementary notches, each inner point is a convex
combination of two points of height zero and another inner point. Strictly
positive coefficients at the two outer points force all inner heights to
vanish. Flat hull-side points are included by allowing `gamma i = 0`. -/
theorem notch_band_heights_zero {ι κ : Type*} [Fintype ι]
    (outer : κ → ℝ) (inner : ι → ℝ)
    (left right : ι → κ) (next : ι → ι)
    (alpha beta gamma : ι → ℝ)
    (houter : ∀ j, outer j = 0)
    (halpha : ∀ i, 0 < alpha i) (hbeta : ∀ i, 0 < beta i)
    (hgamma : ∀ i, 0 ≤ gamma i)
    (hsum : ∀ i, alpha i + beta i + gamma i = 1)
    (hcombination : ∀ i, inner i = alpha i * outer (left i) +
      beta i * outer (right i) + gamma i * inner (next i)) :
    ∀ i, inner i = 0 := by
  apply strict_contraction_heights_zero inner next gamma
  · intro i
    exact ⟨hgamma i, by linarith [halpha i, hbeta i, hsum i]⟩
  · intro i
    simpa only [houter, mul_zero, zero_add] using hcombination i

/-- Height form of the local coplanarity test. A point of positive height
proportional to `d` and `d` itself cannot have a nontrivial nonnegative
combination of height zero unless `d` has height zero. The coefficient
`delta` need not be at most one, so the quadrilateral variant is included. -/
theorem local_coplanarity_height
    (d y delta beta gamma : ℝ)
    (hdelta : 0 < delta) (hbeta : 0 ≤ beta) (hgamma : 0 ≤ gamma)
    (hactive : 0 < beta + gamma)
    (hy : y = delta * d) (hintersection : 0 = beta * d + gamma * y) :
    d = 0 := by
  have hcoefficient : 0 < beta + gamma * delta := by
    by_cases hgzero : gamma = 0
    · simp only [hgzero, zero_mul, add_zero] at hactive ⊢
      exact hactive
    · have hgpos : 0 < gamma := lt_of_le_of_ne hgamma (Ne.symm hgzero)
      have hprod := mul_pos hgpos hdelta
      linarith
  have hproduct : (beta + gamma * delta) * d = 0 := by
    rw [hy] at hintersection
    nlinarith [hintersection]
  exact (mul_eq_zero.mp hproduct).resolve_left (ne_of_gt hcoefficient)

/-- The elementary strict inequality used in both residual height arguments.
For a negative height, multiplication by a factor strictly between zero
and one moves the height strictly toward zero. -/
private theorem source_lt_negative_contraction
    {a x y : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hy : y = a * x) (hyneg : y < 0) : x < y := by
  have hxneg : x < 0 := by
    by_contra hx
    have hprod := mul_nonneg ha.le (le_of_not_gt hx)
    linarith [hy]
  have hprod := mul_pos (sub_pos.mpr ha1) (neg_pos.mpr hxneg)
  nlinarith [hy]

/-- A nonnegative weighted cancellation with one negative summand forces
the other height to be positive. This includes the initially allowed case
`c = 0`, which the cancellation itself rules out. -/
private theorem positive_height_of_balance
    {b c y z : ℝ} (hb : 0 < b) (hc : 0 ≤ c)
    (hyneg : y < 0) (hbalance : 0 = b * y + c * z) : 0 < z := by
  by_contra hz
  have hfirst := mul_neg_of_pos_of_neg hb hyneg
  have hsecond := mul_nonpos_of_nonneg_of_nonpos hc (le_of_not_gt hz)
  linarith

private theorem attenuation_negative_impossible
    {a b c d e x y z : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hc : 0 ≤ c)
    (hd1 : d < 1) (he : 0 ≤ e)
    (hy : y = a * x) (hbalance : 0 = b * y + c * z)
    (hx : x = d * y + e * z) (hyneg : y < 0) : False := by
  have hxy := source_lt_negative_contraction ha ha1 hy hyneg
  have hzpos := positive_height_of_balance hb hc hyneg hbalance
  have hprod := mul_pos (sub_pos.mpr hd1) (neg_pos.mpr hyneg)
  have hnonneg := mul_nonneg he hzpos.le
  nlinarith [hx]

/-- The signed-height contradiction for `V9E15_068`. The hypotheses are
the three displayed height equations in the residual proof. They force
the heights of vertices 1 and 6 to vanish without a generic-position
assumption and without assuming `c > 0`. -/
theorem attenuation_heights_zero
    (a b c d e x y z : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hc : 0 ≤ c)
    (hd1 : d < 1) (he : 0 ≤ e)
    (hy : y = a * x) (hbalance : 0 = b * y + c * z)
    (hx : x = d * y + e * z) : x = 0 ∧ y = 0 := by
  have hyzero : y = 0 := by
    by_contra hyzero
    rcases lt_or_gt_of_ne hyzero with hyneg | hypos
    · exact attenuation_negative_impossible ha ha1 hb hc hd1 he
        hy hbalance hx hyneg
    · apply attenuation_negative_impossible
        (x := -x) (y := -y) (z := -z) ha ha1 hb hc hd1 he
      · nlinarith [hy]
      · nlinarith [hbalance]
      · nlinarith [hx]
      · linarith
  have hxzero : x = 0 := by
    have hmul : a * x = 0 := by linarith [hy]
    exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt ha)
  exact ⟨hxzero, hyzero⟩

/-- In `V9E15_068`, a nonzero remaining height forces a zero hull
coefficient. Geometrically the alternatives are the two flat hull-side
ports `(5,7)` in face 3 and `(8,2)` in face 4. The theorem records the
coefficient alternative; identifying those ports is a separate lemma. -/
theorem v068_flat_coefficient_alternative
    (a b c d e k u x y z t : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hc : 0 ≤ c)
    (hd1 : d < 1) (he : 0 ≤ e)
    (hy : y = a * x) (hbalance : 0 = b * y + c * z)
    (hx : x = d * y + e * z) (ht : 0 = u * x + k * t)
    (hnonzero : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0) :
    c = 0 ∨ k = 0 := by
  obtain ⟨hxzero, hyzero⟩ := attenuation_heights_zero
    a b c d e x y z ha ha1 hb hc hd1 he hy hbalance hx
  by_cases hczero : c = 0
  · exact Or.inl hczero
  by_cases hkzero : k = 0
  · exact Or.inr hkzero
  have hzproduct : c * z = 0 := by simpa [hyzero] using hbalance.symm
  have hz : z = 0 := (mul_eq_zero.mp hzproduct).resolve_left hczero
  have htproduct : k * t = 0 := by simpa [hxzero] using ht.symm
  have htzero : t = 0 := (mul_eq_zero.mp htproduct).resolve_left hkzero
  rcases hnonzero with h | h | h | h
  · exact False.elim (h hxzero)
  · exact False.elim (h hyzero)
  · exact False.elim (h hz)
  · exact False.elim (h htzero)

private theorem notch_negative_impossible
    {a b c d e f p q x y z w : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hc : 0 ≤ c)
    (he : 0 ≤ e) (hf : 0 < f) (hsum : d + e + f = 1)
    (hp : 0 < p) (hq : 0 < q)
    (hy : y = a * x) (hbalance : 0 = b * y + c * z)
    (hx : x = d * y + e * z + f * w)
    (hnotch : 0 = p * x + q * w) (hyneg : y < 0) : False := by
  have hxy := source_lt_negative_contraction ha ha1 hy hyneg
  have hxneg : x < 0 := lt_trans hxy hyneg
  have hzpos := positive_height_of_balance hb hc hyneg hbalance
  have hd1 : d < 1 := by linarith
  have hwneg : w < 0 := by
    by_contra hw
    have hfw := mul_nonneg hf.le (le_of_not_gt hw)
    have hez := mul_nonneg he hzpos.le
    have hdy := mul_pos (sub_pos.mpr hd1) (neg_pos.mpr hyneg)
    nlinarith [hx]
  have hpx := mul_neg_of_pos_of_neg hp hxneg
  have hqw := mul_neg_of_pos_of_neg hq hwneg
  linarith

/-- The signed-height argument for `V9E15_057` after the complementary
notch has supplied its strict convex-combination equation. Here
`x,y,z,w` are the heights of vertices `1,6,7,8`, respectively. -/
theorem notch_heights_zero
    (a b c d e f p q x y z w : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hc : 0 < c)
    (he : 0 ≤ e) (hf : 0 < f) (hsum : d + e + f = 1)
    (hp : 0 < p) (hq : 0 < q)
    (hy : y = a * x) (hbalance : 0 = b * y + c * z)
    (hx : x = d * y + e * z + f * w)
    (hnotch : 0 = p * x + q * w) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  have hyzero : y = 0 := by
    by_contra hyzero
    rcases lt_or_gt_of_ne hyzero with hyneg | hypos
    · exact notch_negative_impossible ha ha1 hb hc.le he hf hsum
        hp hq hy hbalance hx hnotch hyneg
    · apply notch_negative_impossible
        (x := -x) (y := -y) (z := -z) (w := -w)
        ha ha1 hb hc.le he hf hsum hp hq
      · nlinarith [hy]
      · nlinarith [hbalance]
      · nlinarith [hx]
      · nlinarith [hnotch]
      · linarith
  have hxzero : x = 0 := by
    have hmul : a * x = 0 := by linarith [hy]
    exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt ha)
  have hz : z = 0 := by
    have hmul : c * z = 0 := by simpa [hyzero] using hbalance.symm
    exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hc)
  have hw : w = 0 := by
    have hmul : f * w = 0 := by simpa [hxzero, hyzero, hz] using hx.symm
    exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hf)
  exact ⟨hxzero, hyzero, hz, hw⟩

/-- The last height in the `057` argument vanishes if its hull coefficient
is positive. Equivalently, noncoplanarity forces a zero hull coefficient.
The strict notch equation is explicit among the hypotheses. -/
theorem v057_flat_coefficient_alternative
    (a b c d e f p q k u x y z w t : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hc : 0 ≤ c)
    (he : 0 ≤ e) (hf : 0 < f) (hsum : d + e + f = 1)
    (hp : 0 < p) (hq : 0 < q)
    (hy : y = a * x) (hbalance : 0 = b * y + c * z)
    (hx : x = d * y + e * z + f * w)
    (hnotch : 0 = p * x + q * w) (ht : 0 = k * t + u * x)
    (hnonzero : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0 ∨ t ≠ 0) :
    c = 0 ∨ k = 0 := by
  by_cases hczero : c = 0
  · exact Or.inl hczero
  have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hczero)
  obtain ⟨hxzero, hyzero, hz, hw⟩ := notch_heights_zero
    a b c d e f p q x y z w ha ha1 hb hcpos he hf hsum hp hq
    hy hbalance hx hnotch
  by_cases hkzero : k = 0
  · exact Or.inr hkzero
  have htproduct : k * t = 0 := by simpa [hxzero] using ht.symm
  have htzero : t = 0 := (mul_eq_zero.mp htproduct).resolve_left hkzero
  rcases hnonzero with h | h | h | h | h
  · exact False.elim (h hxzero)
  · exact False.elim (h hyzero)
  · exact False.elim (h hz)
  · exact False.elim (h hw)
  · exact False.elim (h htzero)

/-- Once the local coplanarity argument has put all but vertices 4 and 7
in a plane, the remaining `033` hull equations force a flat coefficient.
If vertex 7 is off the plane, both omitted vertices of its triangular-hull
face are on the opposite hull side. -/
theorem v033_flat_coefficient_alternative
    (height4 height7 coeff5 coeff71 coeff75 : ℝ)
    (hnonzero : height4 ≠ 0 ∨ height7 ≠ 0)
    (hface5 : coeff5 * height4 = 0)
    (hface71 : coeff71 * height7 = 0)
    (hface75 : coeff75 * height7 = 0) :
    coeff5 = 0 ∨ (coeff71 = 0 ∧ coeff75 = 0) := by
  rcases hnonzero with h4 | h7
  · exact Or.inl ((mul_eq_zero.mp hface5).resolve_right h4)
  · exact Or.inr ⟨(mul_eq_zero.mp hface71).resolve_right h7,
      (mul_eq_zero.mp hface75).resolve_right h7⟩

end Ununfoldability.Vertex.Minima
