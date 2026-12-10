module

public import Ununfoldability.Vertex.Minima.TriangleBarycentric
public import Mathlib.Tactic.Module

@[expose] public section

noncomputable section

/-!
# Actual intersections and uniqueness of triangle cevians

Two rays from different hull vertices through points with strictly
positive triangle coefficients intersect. Their intersection and both
positive ray parameters are constructed explicitly. Affine independence
makes the intersection unique. These are the geometric ingredients for
the three-plane residual `009`, without a generic-position assumption.
Uncompiled draft.
-/

namespace Ununfoldability.Vertex.Minima

open Set
open scoped BigOperators

section VectorSpace

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Uniqueness of the three coefficients in an actual nondegenerate
triangle, stated directly as vector equations. -/
theorem triangle_coefficients_unique {a b c : E}
    (hind : AffineIndependent ℝ (![a, b, c] : Fin 3 → E))
    {alpha beta gamma alpha' beta' gamma' : ℝ}
    (hsum : alpha + beta + gamma = 1)
    (hsum' : alpha' + beta' + gamma' = 1)
    (heq : alpha • a + beta • b + gamma • c =
      alpha' • a + beta' • b + gamma' • c) :
    alpha = alpha' ∧ beta = beta' ∧ gamma = gamma' := by
  let p : Fin 3 → E := ![a, b, c]
  let w : Fin 3 → ℝ := ![alpha, beta, gamma]
  let w' : Fin 3 → ℝ := ![alpha', beta', gamma']
  have hw : ∑ i : Fin 3, w i = 1 := by
    simpa [w, Fin.sum_univ_succ, add_assoc] using hsum
  have hw' : ∑ i : Fin 3, w' i = 1 := by
    simpa [w', Fin.sum_univ_succ, add_assoc] using hsum'
  have hcomb : Finset.univ.affineCombination ℝ p w =
      Finset.univ.affineCombination ℝ p w' := by
    rw [Finset.affineCombination_eq_linear_combination Finset.univ p w hw,
      Finset.affineCombination_eq_linear_combination Finset.univ p w' hw']
    simpa [p, w, w', Fin.sum_univ_succ, add_assoc] using heq
  have hw_eq := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ p).mp hind
    w w' hw hw' hcomb
  exact ⟨congrFun hw_eq 0, congrFun hw_eq 1, congrFun hw_eq 2⟩

/-- Two actual interior cevians meet on their positive rays. The formula
also exhibits three positive coefficients of the intersection itself. -/
theorem exists_triangle_cevian_intersection {a b c x y : E}
    {alpha beta gamma delta epsilon zeta : ℝ}
    (ha : 0 < alpha) (hb : 0 < beta) (hc : 0 < gamma)
    (hd : 0 < delta) (he : 0 < epsilon) (hz : 0 < zeta)
    (hsum : alpha + beta + gamma = 1)
    (hsum' : delta + epsilon + zeta = 1)
    (hx : x = alpha • a + beta • b + gamma • c)
    (hy : y = delta • a + epsilon • b + zeta • c) :
    ∃ q : E, ∃ t s : ℝ, 0 < t ∧ 0 < s ∧
      q = (1 - t) • a + t • x ∧ q = (1 - s) • b + s • y ∧
      ∃ u v w : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u + v + w = 1 ∧
        q = u • a + v • b + w • c := by
  let D : ℝ := beta * zeta + gamma * (delta + zeta)
  have hDpos : 0 < D := add_pos (mul_pos hb hz) (mul_pos hc (add_pos hd hz))
  have hD : D ≠ 0 := ne_of_gt hDpos
  let q : E := (gamma * delta / D) • a + (beta * zeta / D) • b +
    (gamma * zeta / D) • c
  refine ⟨q, zeta / D, gamma / D, div_pos hz hDpos, div_pos hc hDpos, ?_, ?_,
    gamma * delta / D, beta * zeta / D, gamma * zeta / D,
    div_pos (mul_pos hc hd) hDpos, div_pos (mul_pos hb hz) hDpos,
    div_pos (mul_pos hc hz) hDpos, ?_, rfl⟩
  · have ha' : alpha = 1 - beta - gamma := by linarith
    dsimp [q]
    rw [hx, ha']
    match_scalars <;> field_simp [hD] <;> dsimp [D] <;> ring
  · have he' : epsilon = 1 - delta - zeta := by linarith
    dsimp [q]
    rw [hy, he']
    match_scalars <;> field_simp [hD] <;> dsimp [D] <;> ring
  · field_simp [hD]
    dsimp [D]
    ring

/-- The two actual lines of interior cevians have at most one
intersection. Positivity rules out the parallel or coincident-line case. -/
theorem triangle_cevian_intersection_unique {a b c x y q q' : E}
    (hind : AffineIndependent ℝ (![a, b, c] : Fin 3 → E))
    {alpha beta gamma delta epsilon zeta t s t' s' : ℝ}
    (hb : 0 < beta) (hc : 0 < gamma) (hd : 0 < delta) (hz : 0 < zeta)
    (hsum : alpha + beta + gamma = 1) (hsum' : delta + epsilon + zeta = 1)
    (hx : x = alpha • a + beta • b + gamma • c)
    (hy : y = delta • a + epsilon • b + zeta • c)
    (hq : q = (1 - t) • a + t • x) (hq' : q = (1 - s) • b + s • y)
    (hr : q' = (1 - t') • a + t' • x) (hr' : q' = (1 - s') • b + s' • y) :
    q = q' := by
  let D : ℝ := beta * zeta + gamma * (delta + zeta)
  have hD : D ≠ 0 := ne_of_gt (add_pos (mul_pos hb hz) (mul_pos hc (add_pos hd hz)))
  have hparameter (u v : ℝ)
      (heq : (1 - u) • a + u • x = (1 - v) • b + v • y) : u * D = zeta := by
    have hcomb : (1 - u + u * alpha) • a + (u * beta) • b + (u * gamma) • c =
        (v * delta) • a + (1 - v + v * epsilon) • b + (v * zeta) • c := by
      calc
        _ = (1 - u) • a + u • x := by rw [hx]; module
        _ = (1 - v) • b + v • y := heq
        _ = _ := by rw [hy]; module
    obtain ⟨_, hB, hC⟩ := triangle_coefficients_unique hind
      (by linear_combination u * hsum) (by linear_combination v * hsum') hcomb
    have he' : epsilon = 1 - delta - zeta := by linarith
    rw [he'] at hB
    dsimp [D]
    linear_combination zeta * hB + (delta + zeta) * hC
  have ht := hparameter t s (hq.symm.trans hq')
  have ht' := hparameter t' s' (hr.symm.trans hr')
  have heq : t = t' := mul_right_cancel₀ hD (ht.trans ht'.symm)
  rw [hq, hr, heq]

/-- If a point is on the positive ray from each endpoint toward the
other, it lies in the actual open segment between them. -/
theorem mem_openSegment_of_opposite_positive_rays {a b q : E} (hab : a ≠ b)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (hq : q = (1 - t) • a + t • b)
    (hq' : q = (1 - s) • b + s • a) : q ∈ openSegment ℝ a b := by
  have hproduct : (t + s - 1) • (b - a) = 0 := by
    calc
      _ = ((1 - t) • a + t • b) - ((1 - s) • b + s • a) := by module
      _ = 0 := sub_eq_zero.mpr (hq.symm.trans hq')
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hsum : t + s = 1 := by
    have hz := (smul_eq_zero.mp hproduct).resolve_right hne
    linarith
  exact ⟨1 - t, t, by linarith, ht, by ring, hq.symm⟩

/-- Two distinct zero-height points in a nondegenerate triangle determine
its zero-height line. This algebraic form avoids a plane-intersection rank
argument in the residual proof. -/
theorem cevian_mem_zero_height_line
    (height : E →ᵃ[ℝ] ℝ) {a b c x y q : E}
    {alpha beta gamma delta epsilon zeta s : ℝ}
    (hsum : alpha + beta + gamma = 1) (hsum' : delta + epsilon + zeta = 1)
    (hx : x = alpha • a + beta • b + gamma • c)
    (hy : y = delta • a + epsilon • b + zeta • c)
    (hq : q = (1 - s) • x + s • b)
    (ha : height a = 0) (hyzero : height y = 0) (hqzero : height q = 0)
    (hb : height b ≠ 0) (hzeta : zeta ≠ 0) :
    ∃ t : ℝ, q = (1 - t) • a + t • y := by
  let t : ℝ := (1 - s) * gamma / zeta
  have hC : t * zeta = (1 - s) * gamma := by
    dsimp [t]
    exact div_mul_cancel₀ _ hzeta
  have hxheight := affine_height_of_three_point_combination height hsum hx
  have hyheight := affine_height_of_three_point_combination height hsum' hy
  have hqheight := affine_height_of_two_point_combination height
    (show (1 - s) + s = 1 by ring) hq
  have hY : 0 = epsilon * height b + zeta * height c := by
    simpa only [hyzero, ha, mul_zero, zero_add] using hyheight
  have hQ : 0 = ((1 - s) * beta + s) * height b +
      ((1 - s) * gamma) * height c := by
    rw [hxheight, ha, mul_zero, zero_add, hqzero] at hqheight
    nlinarith [hqheight]
  have hproduct : (((1 - s) * beta + s) - t * epsilon) * height b = 0 := by
    linear_combination -hQ + t * hY + height c * hC
  have hB : (1 - s) * beta + s = t * epsilon :=
    sub_eq_zero.mp ((mul_eq_zero.mp hproduct).resolve_right hb)
  have hA : (1 - s) * alpha = 1 - t + t * delta := by
    linear_combination (1 - s) * hsum - t * hsum' - hB + hC
  refine ⟨t, ?_⟩
  rw [hq, hx, hy]
  match_scalars <;> nlinarith [hA, hB, hC]

end VectorSpace

/-- Actual strict triangle coordinates for one spatial point. -/
structure PositiveTriangleCombination (point : Nat → Space) (x a b c : Nat) where
  alpha : ℝ
  beta : ℝ
  gamma : ℝ
  alpha_pos : 0 < alpha
  beta_pos : 0 < beta
  gamma_pos : 0 < gamma
  sum_one : alpha + beta + gamma = 1
  point_eq : point x = alpha • point a + beta • point b + gamma • point c

/-- The strict-interior branch of `009` forces a crossing of its two
nonincident original edges. The three cevian intersections are constructed
and identified using their actual affine coordinates. -/
theorem three_cevian_configuration_crosses
    (point : Nat → Space)
    (hspan : affineSpan ℝ (Set.range (fun i : Fin 9 => point i.val)) = ⊤)
    (hind6 : AffineIndependent ℝ (![point 3, point 5, point 4] : Fin 3 → Space))
    (hind7 : AffineIndependent ℝ (![point 6, point 8, point 7] : Fin 3 → Space))
    (h18 : point 1 ≠ point 8) (h56 : point 5 ≠ point 6)
    (f0 : PositiveTriangleCombination point 0 3 1 2)
    (f8 : PositiveTriangleCombination point 8 3 1 2)
    (g0 : PositiveTriangleCombination point 0 3 5 4)
    (g6 : PositiveTriangleCombination point 6 3 5 4)
    (h1 : PositiveTriangleCombination point 1 6 8 7)
    (h5 : PositiveTriangleCombination point 5 6 8 7) :
    (openSegment ℝ (point 1) (point 8) ∩ openSegment ℝ (point 5) (point 6)).Nonempty := by
  let reference : AffineSubspace ℝ Space := affineSpan ℝ ({point 3, point 5, point 4} : Set Space)
  obtain ⟨height, hnonconstant, hzero⟩ := exists_affine_height_zero_on_proper_subspace
    reference ⟨point 3, mem_affineSpan ℝ (by simp)⟩ (affineSpan_triangle_space_ne_top _ _ _)
  have h3zero : height (point 3) = 0 := hzero _ (mem_affineSpan ℝ (by simp))
  have h4zero : height (point 4) = 0 := hzero _ (mem_affineSpan ℝ (by simp))
  have h5zero : height (point 5) = 0 := hzero _ (mem_affineSpan ℝ (by simp))
  have h0zero : height (point 0) = 0 := by
    simpa only [h3zero, h4zero, h5zero, mul_zero, zero_add] using
      affine_height_of_three_point_combination height g0.sum_one g0.point_eq
  have h6zero : height (point 6) = 0 := by
    simpa only [h3zero, h4zero, h5zero, mul_zero, zero_add] using
      affine_height_of_three_point_combination height g6.sum_one g6.point_eq
  have h8nonzero : height (point 8) ≠ 0 := by
    intro h8zero
    have h7zero : height (point 7) = 0 := by
      have heq := affine_height_of_three_point_combination height h5.sum_one h5.point_eq
      have hprod : h5.gamma * height (point 7) = 0 := by
        simpa only [h5zero, h6zero, h8zero, mul_zero, zero_add] using heq.symm
      exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt h5.gamma_pos)
    have h1zero : height (point 1) = 0 := by
      simpa only [h6zero, h8zero, h7zero, mul_zero, zero_add] using
        affine_height_of_three_point_combination height h1.sum_one h1.point_eq
    have h2zero : height (point 2) = 0 := by
      have heq := affine_height_of_three_point_combination height f0.sum_one f0.point_eq
      have hprod : f0.gamma * height (point 2) = 0 := by
        simpa only [h0zero, h3zero, h1zero, mul_zero, zero_add] using heq.symm
      exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt f0.gamma_pos)
    obtain ⟨i, hi⟩ := exists_nonzero_affine_height_of_span_top
      (fun i : Fin 9 => point i.val) hspan height hnonconstant
    fin_cases i <;> simp_all
  obtain ⟨T, t, s, ht, hs, hT03, hT18, _⟩ := exists_triangle_cevian_intersection
    f0.alpha_pos f0.beta_pos f0.gamma_pos f8.alpha_pos f8.beta_pos f8.gamma_pos
    f0.sum_one f8.sum_one f0.point_eq f8.point_eq
  obtain ⟨U, u, v, hu, hv, hU03, hU56, _⟩ := exists_triangle_cevian_intersection
    g0.alpha_pos g0.beta_pos g0.gamma_pos g6.alpha_pos g6.beta_pos g6.gamma_pos
    g0.sum_one g6.sum_one g0.point_eq g6.point_eq
  obtain ⟨V, r, w, hr, hw, hV65, hV81, _⟩ := exists_triangle_cevian_intersection
    h5.alpha_pos h5.beta_pos h5.gamma_pos h1.alpha_pos h1.beta_pos h1.gamma_pos
    h5.sum_one h1.sum_one h5.point_eq h1.point_eq
  have hTzero : height T = 0 := by
    simpa only [h3zero, h0zero, mul_zero, add_zero] using
      affine_height_of_two_point_combination height (show (1 - t) + t = 1 by ring) hT03
  obtain ⟨k, hT65⟩ := cevian_mem_zero_height_line height h1.sum_one h5.sum_one
    h1.point_eq h5.point_eq hT18 h6zero h5zero hTzero h8nonzero (ne_of_gt h5.gamma_pos)
  have hT56 : T = (1 - (1 - k)) • point 5 + (1 - k) • point 6 := by
    rw [hT65]
    module
  have hT81 : T = (1 - (1 - s)) • point 8 + (1 - s) • point 1 := by
    rw [hT18]
    module
  have hTU : T = U := triangle_cevian_intersection_unique hind6
    g0.beta_pos g0.gamma_pos g6.alpha_pos g6.gamma_pos g0.sum_one g6.sum_one
    g0.point_eq g6.point_eq hT03 hT56 hU03 hU56
  have hTV : T = V := triangle_cevian_intersection_unique hind7
    h5.beta_pos h5.gamma_pos h1.alpha_pos h1.gamma_pos h5.sum_one h1.sum_one
    h5.point_eq h1.point_eq hT65 hT81 hV65 hV81
  refine ⟨T, ?_, ?_⟩
  · exact mem_openSegment_of_opposite_positive_rays h18 hs hw hT18
      (by simpa only [← hTV] using hV81)
  · exact mem_openSegment_of_opposite_positive_rays h56 hv hr
      (by simpa only [← hTU] using hU56) (by simpa only [← hTV] using hV65)

end Ununfoldability.Vertex.Minima

end
