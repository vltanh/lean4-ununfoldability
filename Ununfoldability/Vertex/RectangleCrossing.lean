module

public import Ununfoldability.Vertex.SupportStrip
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

noncomputable section

/-!
# Crossing continuous arcs between opposite strict supports

Two arcs joining opposite sides of a rectangle must meet. Here the side
conditions are expressed directly by strict coordinate inequalities, so
no normalization or polygon-convexity premise is needed.

If the arcs were disjoint, their difference on the parameter square would
have a continuous complex logarithm. The principal branch works on three
sides. On the fourth side its continuation differs by two pi times `I`,
contradicting uniqueness of a covering lift. This supplies the planar
crossing ingredient without assuming a polygonal Jordan theorem.

Uncompiled source draft.
-/

namespace Ununfoldability.Vertex

open Set unitInterval

private def planeComplex (p : Plane) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

private theorem planeComplex_injective : Function.Injective planeComplex := by
  intro p q hpq
  exact Prod.ext (by simpa [planeComplex] using congrArg Complex.re hpq)
    (by simpa [planeComplex] using congrArg Complex.im hpq)

private theorem continuous_exp_lifts_eq {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {f g : X → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (hexp : ∀ x, Complex.exp (f x) = Complex.exp (g x))
    (x₀ : X) (h₀ : f x₀ = g x₀) : f = g := by
  apply Complex.isCoveringMap_exp.eq_of_comp_eq hf hg ?_ x₀ h₀
  funext x
  exact Subtype.ext (hexp x)

/-- A left-to-right arc and a bottom-to-top arc meet whenever all points
of each arc lie strictly between the other arc's support endpoints. -/
theorem continuous_arcs_cross_of_opposite_strict_supports
    (p q : C(I, Plane))
    (hleft : ∀ t, (p 0).1 < (q t).1)
    (hright : ∀ t, (q t).1 < (p 1).1)
    (hbottom : ∀ s, (q 0).2 < (p s).2)
    (htop : ∀ s, (p s).2 < (q 1).2) :
    (Set.range p ∩ Set.range q).Nonempty := by
  classical
  by_contra hdisjoint
  have hne (s t : I) : p s ≠ q t := by
    intro heq
    exact hdisjoint ⟨p s, ⟨s, rfl⟩, ⟨t, heq.symm⟩⟩
  let D : C(I × I, ℂ) := {
    toFun := fun st => planeComplex (p st.1) - planeComplex (q st.2)
    continuous_toFun := by dsimp [planeComplex]; fun_prop }
  have hDne (st : I × I) : D st ≠ 0 := by
    intro hz
    apply hne st.1 st.2
    apply planeComplex_injective
    exact sub_eq_zero.mp hz
  have hL (t : I) : (D (0, t)).re < 0 := by
    simpa [D, planeComplex, sub_neg] using hleft t
  have hR (t : I) : 0 < (D (1, t)).re := by
    simpa [D, planeComplex, sub_pos] using hright t
  have hB (s : I) : 0 < (D (s, 0)).im := by
    simpa [D, planeComplex, sub_pos] using hbottom s
  have hT (s : I) : (D (s, 1)).im < 0 := by
    simpa [D, planeComplex, sub_neg] using htop s
  letI : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  letI : LocallyPathConnectedSpace I :=
    (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨F, ⟨hFzero, hFlift⟩, _⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts D
      (a₀ := ((0, 0) : I × I)) (Complex.exp_log (hDne (0, 0)))
      (fun st => by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hDne st)
  have hFexp (st : I × I) : Complex.exp (F st) = D st := congrFun hFlift st
  have hlogB : Continuous (fun s : I => Complex.log (D (s, 0))) :=
    (D.continuous.comp (continuous_id.prodMk continuous_const)).clog
      (fun s => Or.inr (ne_of_gt (hB s)))
  have hlogR : Continuous (fun t : I => Complex.log (D (1, t))) :=
    (D.continuous.comp (continuous_const.prodMk continuous_id)).clog
      (fun t => Or.inl (hR t))
  have hlogT : Continuous (fun s : I => Complex.log (D (s, 1))) :=
    (D.continuous.comp (continuous_id.prodMk continuous_const)).clog
      (fun s => Or.inr (ne_of_lt (hT s)))
  have hlogL : Continuous (fun t : I => Complex.log (-D (0, t)) +
      (Real.pi : ℂ) * Complex.I) := by
    apply Continuous.add _ continuous_const
    exact (D.continuous.comp (continuous_const.prodMk continuous_id)).neg.clog
      (fun t => Or.inl (by
        change 0 < (-D (0, t)).re
        exact Complex.neg_re _ ▸ neg_pos.mpr (hL t)))
  have hFB : (fun s : I => F (s, 0)) = fun s => Complex.log (D (s, 0)) :=
    continuous_exp_lifts_eq
      (F.continuous.comp (continuous_id.prodMk continuous_const)) hlogB
      (fun s => (hFexp (s, 0)).trans (Complex.exp_log (hDne (s, 0))).symm)
      0 hFzero
  have hFR : (fun t : I => F (1, t)) = fun t => Complex.log (D (1, t)) :=
    continuous_exp_lifts_eq
      (F.continuous.comp (continuous_const.prodMk continuous_id)) hlogR
      (fun t => (hFexp (1, t)).trans (Complex.exp_log (hDne (1, t))).symm)
      0 (congrFun hFB 1)
  have hFT : (fun s : I => F (s, 1)) = fun s => Complex.log (D (s, 1)) :=
    continuous_exp_lifts_eq
      (F.continuous.comp (continuous_id.prodMk continuous_const)) hlogT
      (fun s => (hFexp (s, 1)).trans (Complex.exp_log (hDne (s, 1))).symm)
      1 (congrFun hFR 1)
  have hstart : Complex.log (D (0, 0)) =
      Complex.log (-D (0, 0)) + (Real.pi : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [Complex.log_re]
    · simp only [Complex.log_im, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero]
      linarith [Complex.arg_neg_eq_arg_sub_pi_of_im_pos (hB 0)]
  have hFL : (fun t : I => F (0, t)) = fun t =>
      Complex.log (-D (0, t)) + (Real.pi : ℂ) * Complex.I := by
    apply continuous_exp_lifts_eq
      (F.continuous.comp (continuous_const.prodMk continuous_id)) hlogL ?_ 0
      (hFzero.trans hstart)
    intro t
    change Complex.exp (F (0, t)) = Complex.exp
      (Complex.log (-D (0, t)) + (Real.pi : ℂ) * Complex.I)
    rw [hFexp, Complex.exp_add, Complex.exp_log (neg_ne_zero.mpr (hDne (0, t))),
      Complex.exp_pi_mul_I]
    ring
  have hcontr := (congrFun hFT 0).symm.trans (congrFun hFL 1)
  have him := congrArg Complex.im hcontr
  simp only [Complex.log_im, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, add_zero] at him
  linarith [Complex.arg_neg_eq_arg_add_pi_of_im_neg (hT 0), Real.pi_pos]

end Ununfoldability.Vertex

end
