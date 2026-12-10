module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# Affine heights of actual spatial configurations

The scalar residual arguments require a nonzero height and equations obtained
from barycentric point relations. These theorems derive those inputs from
actual affine maps and actual vector equations. A nonconstant affine height
cannot vanish on a point family whose affine span is the whole space. If all
other points lie in the reference plane, a specified residual point therefore
has nonzero height. A nonempty proper reference affine subspace also supplies
such a nonconstant height, by a linear functional annihilating its direction.

The results hold in any real vector space, in particular for
`p : Fin n → (Fin 3 → ℝ)`. They do not assume the residual conclusion as a
geometric validity predicate. Identifying a particular face configuration
with the explicit barycentric equations remains a separate obligation.
-/

namespace Ununfoldability.Vertex.Minima

open Set
open scoped BigOperators

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A nonempty proper reference affine subspace admits an actual nonconstant
affine height vanishing on it. The functional is constructed from the dual
of the quotient by its direction, then translated by a reference point. -/
theorem exists_affine_height_zero_on_proper_subspace
    (reference : AffineSubspace ℝ E) (hne : (reference : Set E).Nonempty)
    (hproper : reference ≠ ⊤) :
    ∃ height : E →ᵃ[ℝ] ℝ, height.linear ≠ 0 ∧
      ∀ x ∈ reference, height x = 0 := by
  classical
  have hdirection : reference.direction < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro heq
    exact hproper ((AffineSubspace.direction_eq_top_iff_of_nonempty hne).mp heq)
  obtain ⟨ell, hell, hmap⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top
      (p := reference.direction) hdirection inferInstance
  obtain ⟨p₀, hp₀⟩ := hne
  refine ⟨ell.toAffineMap - AffineMap.const ℝ E (ell p₀), ?_, ?_⟩
  · simpa only [AffineMap.sub_linear, LinearMap.toAffineMap_linear,
      AffineMap.const_linear, sub_zero] using hell
  · intro x hx
    change ell x - ell p₀ = 0
    rw [← map_sub]
    have hdir : x - p₀ ∈ reference.direction := by
      simpa only [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hx hp₀
    have hm := Submodule.mem_map_of_mem (f := ell) hdir
    simpa only [hmap, Submodule.mem_bot] using hm

/-- A height vanishing at the reference points vanishes on their entire
affine span, including any face already proved to lie in that plane. -/
theorem affine_height_zero_on_affineSpan (height : E →ᵃ[ℝ] ℝ)
    {s : Set E} (hs : ∀ x ∈ s, height x = 0)
    {q : E} (hq : q ∈ affineSpan ℝ s) : height q = 0 := by
  have hagree : s.EqOn height (AffineMap.const ℝ E (0 : ℝ)) := by
    intro x hx
    exact hs x hx
  exact AffineMap.eqOn_affineSpan hagree hq

theorem affine_height_zero_on_convexHull (height : E →ᵃ[ℝ] ℝ)
    {s : Set E} (hs : ∀ x ∈ s, height x = 0)
    {q : E} (hq : q ∈ convexHull ℝ s) : height q = 0 :=
  affine_height_zero_on_affineSpan height hs (convexHull_subset_affineSpan s hq)

/-- Full affine span rules out zero height at every original point. The
nonconstancy input is the explicit nonzero linear part of the affine map. -/
theorem exists_nonzero_affine_height_of_span_top {ι : Type*} (p : ι → E)
    (hspan : affineSpan ℝ (Set.range p) = ⊤)
    (height : E →ᵃ[ℝ] ℝ) (hnonconstant : height.linear ≠ 0) :
    ∃ i, height (p i) ≠ 0 := by
  classical
  by_contra hex
  have hzero : ∀ i, height (p i) = 0 := by
    intro i
    by_contra hi
    exact hex ⟨i, hi⟩
  have heq : height = AffineMap.const ℝ E (0 : ℝ) := by
    apply AffineMap.ext_on hspan
    rintro x ⟨i, rfl⟩
    exact hzero i
  apply hnonconstant
  rw [heq, AffineMap.const_linear]

/-- If all points outside an explicit residual index set have height zero,
one of the residual points has nonzero height. -/
theorem exists_nonzero_residual_height {ι : Type*} (p : ι → E)
    (hspan : affineSpan ℝ (Set.range p) = ⊤)
    (height : E →ᵃ[ℝ] ℝ) (hnonconstant : height.linear ≠ 0)
    (residual : Set ι) (hzero : ∀ i, i ∉ residual → height (p i) = 0) :
    ∃ i ∈ residual, height (p i) ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ := exists_nonzero_affine_height_of_span_top p hspan height hnonconstant
  refine ⟨i, ?_, hi⟩
  by_contra hout
  exact hi (hzero i hout)

/-- The zero heights outside the residual set can themselves be derived
from actual containment in the affine span of the reference points. -/
theorem exists_nonzero_residual_height_of_affineSpan {ι : Type*} (p : ι → E)
    (hspan : affineSpan ℝ (Set.range p) = ⊤)
    (height : E →ᵃ[ℝ] ℝ) (hnonconstant : height.linear ≠ 0)
    (reference : Set E) (hreference : ∀ x ∈ reference, height x = 0)
    (residual : Set ι)
    (houtside : ∀ i, i ∉ residual → p i ∈ affineSpan ℝ reference) :
    ∃ i ∈ residual, height (p i) ≠ 0 := by
  apply exists_nonzero_residual_height p hspan height hnonconstant residual
  intro i hi
  exact affine_height_zero_on_affineSpan height hreference (houtside i hi)

/-- Construct both the reference-plane height and a residual point of
nonzero height from spatial containment and full affine span. Neither the
height functional nor the scalar nonzero alternative is assumed. -/
theorem exists_reference_height_with_nonzero_residual {ι : Type*} (p : ι → E)
    (hspan : affineSpan ℝ (Set.range p) = ⊤)
    (reference : AffineSubspace ℝ E) (hne : (reference : Set E).Nonempty)
    (hproper : reference ≠ ⊤) (residual : Set ι)
    (houtside : ∀ i, i ∉ residual → p i ∈ reference) :
    ∃ height : E →ᵃ[ℝ] ℝ, height.linear ≠ 0 ∧
      (∀ x ∈ reference, height x = 0) ∧
      ∃ i ∈ residual, height (p i) ≠ 0 := by
  obtain ⟨height, hnonconstant, hzero⟩ :=
    exists_affine_height_zero_on_proper_subspace reference hne hproper
  refine ⟨height, hnonconstant, hzero, ?_⟩
  exact exists_nonzero_residual_height p hspan height hnonconstant residual
    (fun i hi => hzero (p i) (houtside i hi))

/-- Applying an affine height to an actual barycentric point equation gives
the corresponding weighted scalar equation. Nonnegative weights are not
needed for this identity; the sum-one condition is essential. -/
theorem affine_height_of_barycentric {ι : Type*} (height : E →ᵃ[ℝ] ℝ)
    (s : Finset ι) (p : ι → E) (w : ι → ℝ) (hw : ∑ i ∈ s, w i = 1)
    {q : E} (hq : q = ∑ i ∈ s, w i • p i) :
    height q = ∑ i ∈ s, w i * height (p i) := by
  rw [hq, ← Finset.affineCombination_eq_linear_combination s p w hw,
    Finset.map_affineCombination s p w hw height,
    Finset.affineCombination_eq_linear_combination s (height ∘ p) w hw]
  simp only [Function.comp_apply, smul_eq_mul]

theorem affine_height_of_two_point_combination (height : E →ᵃ[ℝ] ℝ)
    {a b q : E} {α β : ℝ} (hw : α + β = 1) (hq : q = α • a + β • b) :
    height q = α * height a + β * height b := by
  rw [hq, Convex.combo_affine_apply hw]
  rfl

/-- The three-point form used by triangular-hull residual equations. -/
theorem affine_height_of_three_point_combination (height : E →ᵃ[ℝ] ℝ)
    {a b c q : E} {α β γ : ℝ} (hw : α + β + γ = 1)
    (hq : q = α • a + β • b + γ • c) :
    height q = α * height a + β * height b + γ * height c := by
  have hw' : ∑ i : Fin 3, (![α, β, γ] : Fin 3 → ℝ) i = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hw
  have hq' : q = ∑ i : Fin 3, (![α, β, γ] : Fin 3 → ℝ) i •
      (![a, b, c] : Fin 3 → E) i := by
    simpa [Fin.sum_univ_succ, add_assoc] using hq
  simpa [Fin.sum_univ_succ, add_assoc] using
    affine_height_of_barycentric height Finset.univ
      (![a, b, c] : Fin 3 → E) (![α, β, γ] : Fin 3 → ℝ) hw' hq'

/-- Actual finite convex-hull membership supplies nonnegative barycentric
weights, the vector equation, and its scalar height equation together. -/
theorem exists_convex_weights_and_height (height : E →ᵃ[ℝ] ℝ)
    (s : Finset E) {q : E} (hq : q ∈ convexHull ℝ (s : Set E)) :
    ∃ w : E → ℝ, (∀ x ∈ s, 0 ≤ w x) ∧ (∑ x ∈ s, w x = 1) ∧
      q = ∑ x ∈ s, w x • x ∧ height q = ∑ x ∈ s, w x * height x := by
  obtain ⟨w, hwpos, hwsum, hweq⟩ := Finset.mem_convexHull'.mp hq
  refine ⟨w, hwpos, hwsum, hweq.symm, ?_⟩
  exact affine_height_of_barycentric height s id w hwsum hweq.symm

end Ununfoldability.Vertex.Minima
