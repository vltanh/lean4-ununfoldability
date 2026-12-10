module

public import Ununfoldability.Edge.ConvexFaced.CornerConeOverlap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

noncomputable section

/-!
# Actual interior overlap in a coherently oriented polar fan

The regions here are actual convex subsets of the plane. Their common corner
and incident endpoints are explicit points on positive-length polar rays.
Successive ray angles increase by a quantity strictly between zero and pi.

If the total angle of a three- or four-face fan exceeds a full turn, this
module proves actual interior overlap. A small direction just after the
first ray also belongs to the first corner that crosses `2*pi`; sine
subtraction and periodicity give the determinant tests required by
`CornerConeOverlap`.

The polar-ray and coherent-orientation hypotheses are explicit. This module
does not assume that arbitrary rigid placements have already been put in
that form. Deriving it from retained hinges and nonoverlap, then connecting
it to the actual surface model, remains a separate bridge.

Uncompiled Lean draft; no Lean, Lake, build, elaboration, or kernel check
was run.
-/

namespace Ununfoldability.Edge.ConvexFaced

open Set Ununfoldability.Vertex

def polarRay (θ : ℝ) : Plane := (Real.cos θ, Real.sin θ)

theorem cornerDet_scaled_polarRay (r s α β : ℝ) :
    cornerDet (r • polarRay α) (s • polarRay β) = r * s * Real.sin (β - α) := by
  dsimp [cornerDet, polarRay]
  rw [Real.sin_sub]
  ring

/-- The first corner occupies angles `(0, α)`, while the second corner
crosses `2*pi`. Both have aperture less than pi. Their actual convex filled
regions have a common interior point. -/
theorem interior_overlap_of_wrapping_polar_corners
    {A B : Set Plane} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (o : Plane) (α lo hi r₀ r₁ rlo rhi : ℝ)
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hrlo : 0 < rlo) (hrhi : 0 < rhi)
    (hoA : o ∈ A)
    (hA₀ : o + r₀ • polarRay 0 ∈ A) (hA₁ : o + r₁ • polarRay α ∈ A)
    (hoB : o ∈ B)
    (hBlo : o + rlo • polarRay lo ∈ B) (hBhi : o + rhi • polarRay hi ∈ B)
    (hα : 0 < α ∧ α < Real.pi)
    (hlo : lo ≤ 2 * Real.pi) (hhi : 2 * Real.pi < hi)
    (hwidth : hi - lo < Real.pi) :
    (interior A ∩ interior B).Nonempty := by
  let ε : ℝ := min α (hi - 2 * Real.pi) / 2
  have hgap : 0 < hi - 2 * Real.pi := by linarith
  have hmin : 0 < min α (hi - 2 * Real.pi) := lt_min_iff.mpr ⟨hα.1, hgap⟩
  have hε : 0 < ε := by dsimp [ε]; exact div_pos hmin (by norm_num)
  have hεα : ε < α := by
    have hm := min_le_left α (hi - 2 * Real.pi)
    dsimp [ε]
    linarith
  have hεgap : ε < hi - 2 * Real.pi := by
    have hm := min_le_right α (hi - 2 * Real.pi)
    dsimp [ε]
    linarith
  have hsinε : 0 < Real.sin ε :=
    Real.sin_pos_of_pos_of_lt_pi hε (lt_trans hεα hα.2)
  have hsinα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hsinαε : 0 < Real.sin (α - ε) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hα.2])
  have hsinwidth : 0 < Real.sin (hi - lo) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) hwidth
  have hsinlo : 0 < Real.sin (ε - lo) := by
    have h : 0 < Real.sin (ε + 2 * Real.pi - lo) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [show ε + 2 * Real.pi - lo = (ε - lo) + 2 * Real.pi by ring,
      Real.sin_add_two_pi] at h
    exact h
  have hsinhi : 0 < Real.sin (hi - ε) := by
    have h : 0 < Real.sin (hi - 2 * Real.pi - ε) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [show hi - 2 * Real.pi - ε = (hi - ε) - 2 * Real.pi by ring,
      Real.sin_sub_two_pi] at h
    exact h
  apply interior_overlap_of_strict_corner_determinants hA hB o
    (r₀ • polarRay 0) (r₁ • polarRay α)
    (rlo • polarRay lo) (rhi • polarRay hi) ((1 : ℝ) • polarRay ε)
    hoA hA₀ hA₁ hoB hBlo hBhi
  · rw [cornerDet_scaled_polarRay, sub_zero]
    exact mul_pos (mul_pos hr₀ hr₁) hsinα
  · rw [cornerDet_scaled_polarRay]
    exact mul_pos (mul_pos hrlo hrhi) hsinwidth
  · rw [cornerDet_scaled_polarRay, mul_one, sub_zero]
    exact mul_pos hr₀ hsinε
  · rw [cornerDet_scaled_polarRay, one_mul]
    exact mul_pos hr₁ hsinαε
  · rw [cornerDet_scaled_polarRay, mul_one]
    exact mul_pos hrlo hsinlo
  · rw [cornerDet_scaled_polarRay, one_mul]
    exact mul_pos hrhi hsinhi

/-- Three coherently oriented actual convex faces with total angle greater
than a full turn have overlapping first and last face interiors. -/
theorem three_face_polar_fan_overlap
    (region : Fin 3 → Set Plane) (o : Plane) (radius angle : Fin 4 → ℝ)
    (hradius : ∀ i, 0 < radius i) (hzero : angle 0 = 0)
    (hstep : ∀ i : Fin 3,
      0 < angle i.succ - angle i.castSucc ∧
        angle i.succ - angle i.castSucc < Real.pi)
    (hconvex : ∀ i, Convex ℝ (region i))
    (hcorner : ∀ i, o ∈ region i)
    (hstart : ∀ i : Fin 3,
      o + radius i.castSucc • polarRay (angle i.castSucc) ∈ region i)
    (hfinish : ∀ i : Fin 3,
      o + radius i.succ • polarRay (angle i.succ) ∈ region i)
    (htotal : 2 * Real.pi < angle 3) :
    (interior (region 0) ∩ interior (region 2)).Nonempty := by
  have hs₀ := hstep 0
  have hs₁ := hstep 1
  have hs₂ := hstep 2
  change 0 < angle 1 - angle 0 ∧ angle 1 - angle 0 < Real.pi at hs₀
  change 0 < angle 2 - angle 1 ∧ angle 2 - angle 1 < Real.pi at hs₁
  change 0 < angle 3 - angle 2 ∧ angle 3 - angle 2 < Real.pi at hs₂
  simp only [hzero, sub_zero] at hs₀
  have hfirst := hstart 0
  change o + radius 0 • polarRay (angle 0) ∈ region 0 at hfirst
  rw [hzero] at hfirst
  exact interior_overlap_of_wrapping_polar_corners (hconvex 0) (hconvex 2) o
    (angle 1) (angle 2) (angle 3) (radius 0) (radius 1) (radius 2) (radius 3)
    (hradius 0) (hradius 1) (hradius 2) (hradius 3)
    (hcorner 0) hfirst (hfinish 0) (hcorner 2) (hstart 2) (hfinish 2)
    hs₀ (by linarith [hs₀.2, hs₁.2]) htotal hs₂.2

/-- Four coherently oriented actual convex faces with excessive total angle
have overlap between the first face and either the third or fourth face. -/
theorem four_face_polar_fan_overlap
    (region : Fin 4 → Set Plane) (o : Plane) (radius angle : Fin 5 → ℝ)
    (hradius : ∀ i, 0 < radius i) (hzero : angle 0 = 0)
    (hstep : ∀ i : Fin 4,
      0 < angle i.succ - angle i.castSucc ∧
        angle i.succ - angle i.castSucc < Real.pi)
    (hconvex : ∀ i, Convex ℝ (region i))
    (hcorner : ∀ i, o ∈ region i)
    (hstart : ∀ i : Fin 4,
      o + radius i.castSucc • polarRay (angle i.castSucc) ∈ region i)
    (hfinish : ∀ i : Fin 4,
      o + radius i.succ • polarRay (angle i.succ) ∈ region i)
    (htotal : 2 * Real.pi < angle 4) :
    (interior (region 0) ∩ interior (region 2)).Nonempty ∨
      (interior (region 0) ∩ interior (region 3)).Nonempty := by
  have hs₀ := hstep 0
  have hs₁ := hstep 1
  have hs₂ := hstep 2
  have hs₃ := hstep 3
  change 0 < angle 1 - angle 0 ∧ angle 1 - angle 0 < Real.pi at hs₀
  change 0 < angle 2 - angle 1 ∧ angle 2 - angle 1 < Real.pi at hs₁
  change 0 < angle 3 - angle 2 ∧ angle 3 - angle 2 < Real.pi at hs₂
  change 0 < angle 4 - angle 3 ∧ angle 4 - angle 3 < Real.pi at hs₃
  simp only [hzero, sub_zero] at hs₀
  have hfirst := hstart 0
  change o + radius 0 • polarRay (angle 0) ∈ region 0 at hfirst
  rw [hzero] at hfirst
  by_cases hthird : 2 * Real.pi < angle 3
  · left
    exact interior_overlap_of_wrapping_polar_corners (hconvex 0) (hconvex 2) o
      (angle 1) (angle 2) (angle 3) (radius 0) (radius 1) (radius 2) (radius 3)
      (hradius 0) (hradius 1) (hradius 2) (hradius 3)
      (hcorner 0) hfirst (hfinish 0) (hcorner 2) (hstart 2) (hfinish 2)
      hs₀ (by linarith [hs₀.2, hs₁.2]) hthird hs₂.2
  · right
    exact interior_overlap_of_wrapping_polar_corners (hconvex 0) (hconvex 3) o
      (angle 1) (angle 3) (angle 4) (radius 0) (radius 1) (radius 3) (radius 4)
      (hradius 0) (hradius 1) (hradius 3) (hradius 4)
      (hcorner 0) hfirst (hfinish 0) (hcorner 3) (hstart 3) (hfinish 3)
      hs₀ (le_of_not_gt hthird) htotal hs₃.2

end Ununfoldability.Edge.ConvexFaced

end
