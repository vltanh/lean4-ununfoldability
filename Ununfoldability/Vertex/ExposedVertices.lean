module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

/-!
# Exposure and strict antipodal pairs of finite point hulls

An extreme point of a finite convex hull is strictly separated from the
convex hull of all the other generators. The resulting functional uniquely
maximizes at that point on the whole hull. The argument uses the actual
convex hull and continuous linear functionals, not a finite-certificate
predicate.

Finite intersections of open dense complements of dual hyperplanes give
arbitrarily small perturbations taking distinct values on every generator.
Consequently each extreme vertex is incident to a strict antipodal pair.
A functional sandwich around a vertex similarly gives a strict antipodal
pair avoiding that vertex. These statements hold in every real normed space.
-/

namespace Ununfoldability.Vertex

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An extreme generator cannot belong to the hull of the other generators. -/
theorem extreme_not_mem_hull_erase {s : Set E} {a : E}
    (ha : a ∈ (convexHull ℝ s).extremePoints ℝ) :
    a ∉ convexHull ℝ (s \ {a}) := by
  intro h
  have he := inter_extremePoints_subset_extremePoints_of_subset
    (convexHull_mono (sdiff_subset : s \ {a} ⊆ s)) ⟨h, ha⟩
  exact (extremePoints_convexHull_subset he).2 (mem_singleton a)

/-- Strict separation from the hull of all remaining generators. -/
theorem finite_extreme_strict_separator {s : Set E} (hs : s.Finite) {a : E}
    (ha : a ∈ (convexHull ℝ s).extremePoints ℝ) :
    ∃ (f : StrongDual ℝ E) (c : ℝ),
      (∀ x ∈ convexHull ℝ (s \ {a}), f x < c) ∧ c < f a := by
  exact geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((hs.subset sdiff_subset).isClosed_convexHull ℝ) (extreme_not_mem_hull_erase ha)

/-- Every extreme point of a finite hull is the unique maximizer on its
generating set. The singleton case is included without a nonzero claim. -/
theorem finite_extreme_unique_maximum_on_generators {s : Set E} (hs : s.Finite) {a : E}
    (ha : a ∈ (convexHull ℝ s).extremePoints ℝ) :
    ∃ f : StrongDual ℝ E, ∀ x ∈ s, x ≠ a → f x < f a := by
  obtain ⟨f, c, hf, hc⟩ := finite_extreme_strict_separator hs ha
  refine ⟨f, fun x hx hxa => (hf x ?_).trans hc⟩
  exact subset_convexHull ℝ _ ⟨hx, by simpa using hxa⟩

/-- Unique linear maximization on generators extends to their entire hull. -/
theorem unique_maximum_on_convexHull {s : Set E} {a : E} (f : StrongDual ℝ E)
    (h : ∀ x ∈ s, f x ≤ f a ∧ (f a ≤ f x → x = a)) :
    ∀ x ∈ convexHull ℝ s, f x ≤ f a ∧ (f a ≤ f x → x = a) := by
  let target : Set E := {x | f x ≤ f a ∧ (f a ≤ f x → x = a)}
  have hconv : Convex ℝ target := by
    intro x hx y hy u v hu hv huv
    change f (u • x + v • y) ≤ f a ∧
      (f a ≤ f (u • x + v • y) → u • x + v • y = a)
    have hmap : f (u • x + v • y) = u * f x + v * f y := by simp
    have htotal : u * f a + v * f a = f a := by
      rw [← add_mul, huv, one_mul]
    refine ⟨?_, ?_⟩
    · rw [hmap, ← htotal]
      exact add_le_add (mul_le_mul_of_nonneg_left hx.1 hu)
        (mul_le_mul_of_nonneg_left hy.1 hv)
    · intro hm
      by_cases hzero : u = 0
      · have hvone : v = 1 := by linarith
        simpa [hzero, hvone] using hy.2 (by simpa [hzero, hvone] using hm)
      by_cases hzero' : v = 0
      · have huone : u = 1 := by linarith
        simpa [hzero', huone] using hx.2 (by simpa [hzero', huone] using hm)
      have hupos : 0 < u := lt_of_le_of_ne hu (Ne.symm hzero)
      have hvpos : 0 < v := lt_of_le_of_ne hv (Ne.symm hzero')
      have hxmax : f a ≤ f x := by
        by_contra hn
        have hlt := add_lt_add_of_lt_of_le
          (mul_lt_mul_of_pos_left (lt_of_not_ge hn) hupos)
          (mul_le_mul_of_nonneg_left hy.1 hv)
        rw [htotal] at hlt
        rw [hmap] at hm
        exact (not_lt_of_ge hm) hlt
      have hymax : f a ≤ f y := by
        by_contra hn
        have hlt := add_lt_add_of_le_of_lt
          (mul_le_mul_of_nonneg_left hx.1 hu)
          (mul_lt_mul_of_pos_left (lt_of_not_ge hn) hvpos)
        rw [htotal] at hlt
        rw [hmap] at hm
        exact (not_lt_of_ge hm) hlt
      rw [hx.2 hxmax, hy.2 hymax, ← add_smul, huv, one_smul]
  exact fun x hx => convexHull_min (fun y hy => h y hy) hconv hx

theorem strict_maximum_on_convexHull {s : Set E} {a : E} (f : StrongDual ℝ E)
    (h : ∀ x ∈ s, x ≠ a → f x < f a) :
    ∀ x ∈ convexHull ℝ s, x ≠ a → f x < f a := by
  have hmax := unique_maximum_on_convexHull f (fun x hx => by
    by_cases hxa : x = a
    · exact ⟨by simp [hxa], fun _ => hxa⟩
    · exact ⟨(h x hx hxa).le, fun hh => False.elim ((not_le_of_gt (h x hx hxa)) hh)⟩)
  intro x hx hxa
  by_contra hn
  exact hxa ((hmax x hx).2 (le_of_not_gt hn))

/-- A finite-hull extreme point is strictly exposed on the entire hull. -/
theorem finite_extreme_strictly_exposed {s : Set E} (hs : s.Finite) {a : E}
    (ha : a ∈ (convexHull ℝ s).extremePoints ℝ) :
    ∃ f : StrongDual ℝ E, ∀ x ∈ convexHull ℝ s, x ≠ a → f x < f a := by
  obtain ⟨f, hf⟩ := finite_extreme_unique_maximum_on_generators hs ha
  exact ⟨f, strict_maximum_on_convexHull f hf⟩

/-- With at least one other generator, the exposing functional is nonzero. -/
theorem finite_extreme_strictly_exposed_nonzero {s : Set E} (hs : s.Finite) {a : E}
    (ha : a ∈ (convexHull ℝ s).extremePoints ℝ)
    (hother : ∃ b ∈ s, b ≠ a) :
    ∃ f : StrongDual ℝ E, f ≠ 0 ∧
      ∀ x ∈ convexHull ℝ s, x ≠ a → f x < f a := by
  obtain ⟨f, hf⟩ := finite_extreme_strictly_exposed hs ha
  refine ⟨f, ?_, hf⟩
  obtain ⟨b, hb, hba⟩ := hother
  have hlt := hf b (subset_convexHull ℝ s hb) hba
  intro hz
  simp [hz] at hlt

/-- Mathlib's exposed-point predicate agrees with the strict conclusion. -/
theorem finite_extreme_mem_exposedPoints {s : Set E} (hs : s.Finite) {a : E}
    (ha : a ∈ (convexHull ℝ s).extremePoints ℝ) :
    a ∈ (convexHull ℝ s).exposedPoints ℝ := by
  obtain ⟨f, hf⟩ := finite_extreme_strictly_exposed hs ha
  refine ⟨extremePoints_subset ha, f, ?_⟩
  intro x hx
  by_cases hxa : x = a
  · exact ⟨by simp [hxa], fun _ => hxa⟩
  · exact ⟨(hf x hx hxa).le, fun hh => False.elim ((not_le_of_gt (hf x hx hxa)) hh)⟩

/-- The functionals distinguishing two distinct points form an open set. -/
theorem isOpen_dual_distinguishes (x y : E) :
    IsOpen {f : StrongDual ℝ E | f x ≠ f y} :=
  (isClosed_eq (continuous_eval_const x) (continuous_eval_const y)).isOpen_compl

/-- A proper dual hyperplane has empty interior, so its complement is dense. -/
theorem dense_dual_distinguishes {x y : E} (hxy : x ≠ y) :
    Dense {f : StrongDual ℝ E | f x ≠ f y} := by
  let difference : StrongDual ℝ E →ₗ[ℝ] ℝ :=
    { toFun := fun f => f x - f y
      map_add' := by intros; simp; ring
      map_smul' := by intros; simp [mul_sub] }
  have hint : interior (LinearMap.ker difference : Set (StrongDual ℝ E)) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    intro f hf
    have htop := (LinearMap.ker difference).eq_top_of_nonempty_interior' ⟨f, hf⟩
    obtain ⟨g, hg⟩ := geometric_hahn_banach_point_point hxy
    have hz : difference g = 0 := by
      have hm : g ∈ LinearMap.ker difference := by rw [htop]; trivial
      exact hm
    dsimp [difference] at hz
    linarith
  have heq : (LinearMap.ker difference : Set (StrongDual ℝ E))ᶜ =
      {f : StrongDual ℝ E | f x ≠ f y} := by
    ext f
    simp [difference, sub_eq_zero]
  rw [← heq]
  exact interior_eq_empty_iff_dense_compl.1 hint

/-- Arbitrarily small generic perturbations are available: every nonempty
open set of continuous linear functionals contains one taking distinct
values on a prescribed finite set. -/
theorem exists_dual_injectiveOn_mem_open {s : Set E} (hs : s.Finite)
    {u : Set (StrongDual ℝ E)} (hu : IsOpen u) (hne : u.Nonempty) :
    ∃ f ∈ u, Set.InjOn f s := by
  let pairs : Set (E × E) := {p | p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 ≠ p.2}
  let distinguishes : E × E → Set (StrongDual ℝ E) :=
    fun p => {f | f p.1 ≠ f p.2}
  have hpairs : pairs.Finite := (hs.prod hs).subset fun _ hp => ⟨hp.1, hp.2.1⟩
  have hdense : Dense (⋂₀ (distinguishes '' pairs)) :=
    (hpairs.image distinguishes).dense_sInter
      (by rintro _ ⟨p, _, rfl⟩; exact isOpen_dual_distinguishes p.1 p.2)
      (by rintro _ ⟨p, hp, rfl⟩; exact dense_dual_distinguishes hp.2.2)
  obtain ⟨f, hfu, hfd⟩ := hdense.inter_open_nonempty u hu hne
  refine ⟨f, hfu, ?_⟩
  intro x hx y hy hval
  by_contra hxy
  have hp : (x, y) ∈ pairs := ⟨hx, hy, hxy⟩
  have hn : f x ≠ f y := (Set.mem_sInter.1 hfd) (distinguishes (x, y)) ⟨(x, y), hp, rfl⟩
  exact hn hval

theorem strict_minimum_of_injectiveOn {s : Set E} (f : StrongDual ℝ E)
    (hi : Set.InjOn f s) {b : E} (hb : b ∈ s) (hm : IsMinOn f s b) :
    ∀ x ∈ s, x ≠ b → f b < f x := by
  intro x hx hxb
  by_contra hn
  have he : f b = f x := le_antisymm (hm hx) (le_of_not_gt hn)
  exact hxb (hi hb hx he).symm

theorem strict_maximum_of_injectiveOn {s : Set E} (f : StrongDual ℝ E)
    (hi : Set.InjOn f s) {b : E} (hb : b ∈ s) (hm : IsMaxOn f s b) :
    ∀ x ∈ s, x ≠ b → f x < f b := by
  intro x hx hxb
  by_contra hn
  have he : f x = f b := le_antisymm (hm hx) (le_of_not_gt hn)
  exact hxb (hi hx hb he)

theorem strict_minimum_on_convexHull {s : Set E} {a : E} (f : StrongDual ℝ E)
    (h : ∀ x ∈ s, x ≠ a → f a < f x) :
    ∀ x ∈ convexHull ℝ s, x ≠ a → f a < f x := by
  have hm : ∀ x ∈ s, x ≠ a → (-f) x < (-f) a := by
    intro x hx hxa
    simpa using h x hx hxa
  intro x hx hxa
  simpa using strict_maximum_on_convexHull (-f) hm x hx hxa

/-- Every extreme vertex of a finite nontrivial hull is incident to a strict
antipodal pair. Perturbation preserves the chosen strict maximum and removes
all ties, so the minimum is unique as well. -/
theorem finite_extreme_incident_strict_antipodal {s : Set E} (hs : s.Finite) {a : E}
    (ha : a ∈ (convexHull ℝ s).extremePoints ℝ)
    (hother : ∃ b ∈ s, b ≠ a) :
    ∃ b ∈ s, b ≠ a ∧ ∃ f : StrongDual ℝ E, f ≠ 0 ∧
      (∀ x ∈ convexHull ℝ s, x ≠ a → f x < f a) ∧
      (∀ x ∈ convexHull ℝ s, x ≠ b → f b < f x) := by
  obtain ⟨f₀, hf₀⟩ := finite_extreme_unique_maximum_on_generators hs ha
  let u : Set (StrongDual ℝ E) := ⋂ x ∈ s \ {a}, {f | f x < f a}
  have hu : IsOpen u := (hs.subset sdiff_subset).isOpen_biInter
    (fun x _ => isOpen_lt (continuous_eval_const x) (continuous_eval_const a))
  have hne : u.Nonempty := by
    refine ⟨f₀, ?_⟩
    simp only [u, Set.mem_iInter, Set.mem_ofPred_eq]
    intro x hx
    exact hf₀ x hx.1 (by simpa using hx.2)
  obtain ⟨f, hfu, hfi⟩ := exists_dual_injectiveOn_mem_open hs hu hne
  have hfmax : ∀ x ∈ s, x ≠ a → f x < f a := by
    intro x hx hxa
    exact (Set.mem_iInter.1 (Set.mem_iInter.1 hfu x)) ⟨hx, by simpa using hxa⟩
  have haS : a ∈ s := extremePoints_convexHull_subset ha
  obtain ⟨b, hb, hbmin⟩ := hs.isCompact.exists_isMinOn ⟨a, haS⟩ f.continuous.continuousOn
  obtain ⟨c, hc, hca⟩ := hother
  have hcf := hfmax c hc hca
  have hba : b ≠ a := by
    intro hba
    have hbcle := hbmin hc
    rw [hba] at hbcle
    exact (not_le_of_gt hcf) hbcle
  have hfzero : f ≠ 0 := by
    intro hz
    simp [hz] at hcf
  exact ⟨b, hb, hba, f, hfzero, strict_maximum_on_convexHull f hfmax,
    strict_minimum_on_convexHull f (strict_minimum_of_injectiveOn f hfi hb hbmin)⟩

/-- A functional taking values on both sides of a vertex can be perturbed
to give unique extreme vertices, both different from that vertex. This is
the no-common-center ingredient for the strict-antipodal graph. -/
theorem strict_antipodal_avoiding_of_sandwich {s : Set E} (hs : s.Finite)
    {a b c : E} (hb : b ∈ s) (hc : c ∈ s) (f₀ : StrongDual ℝ E)
    (hba : f₀ b < f₀ a) (hac : f₀ a < f₀ c) :
    ∃ lo ∈ s, ∃ hi ∈ s, lo ≠ hi ∧ lo ≠ a ∧ hi ≠ a ∧
      ∃ f : StrongDual ℝ E, f ≠ 0 ∧
        (∀ x ∈ convexHull ℝ s, x ≠ lo → f lo < f x) ∧
        (∀ x ∈ convexHull ℝ s, x ≠ hi → f x < f hi) := by
  let u : Set (StrongDual ℝ E) := {f | f b < f a ∧ f a < f c}
  have hu : IsOpen u := by
    change IsOpen ({f : StrongDual ℝ E | f b < f a} ∩
      {f : StrongDual ℝ E | f a < f c})
    exact (isOpen_lt (continuous_eval_const b) (continuous_eval_const a)).inter
      (isOpen_lt (continuous_eval_const a) (continuous_eval_const c))
  obtain ⟨f, hf, hfi⟩ := exists_dual_injectiveOn_mem_open hs hu ⟨f₀, hba, hac⟩
  obtain ⟨lo, hlo, hmin⟩ := hs.isCompact.exists_isMinOn ⟨b, hb⟩ f.continuous.continuousOn
  obtain ⟨hi, hhi, hmax⟩ := hs.isCompact.exists_isMaxOn ⟨c, hc⟩ f.continuous.continuousOn
  have hleft : f lo < f a := lt_of_le_of_lt (hmin hb) hf.1
  have hright : f a < f hi := lt_of_lt_of_le hf.2 (hmax hc)
  have hlohi : lo ≠ hi := by
    intro he
    rw [he] at hleft
    exact (not_lt_of_ge hleft.le) hright
  have hloa : lo ≠ a := by intro he; simp [he] at hleft
  have hhia : hi ≠ a := by intro he; simp [he] at hright
  have hfzero : f ≠ 0 := by intro hz; simp [hz] at hleft
  exact ⟨lo, hlo, hi, hhi, hlohi, hloa, hhia, f, hfzero,
    strict_minimum_on_convexHull f (strict_minimum_of_injectiveOn f hfi hlo hmin),
    strict_maximum_on_convexHull f (strict_maximum_of_injectiveOn f hfi hhi hmax)⟩

/-- Planar specialization of the dual witness, in the coordinate form used
by the geometric support-strip constructor. -/
theorem planar_dual_coordinates (f : StrongDual ℝ (ℝ × ℝ)) (p : ℝ × ℝ) :
    f p = f (1, 0) * p.1 + f (0, 1) * p.2 := by
  have hp : p = p.1 • (1, 0) + p.2 • (0, 1) := by
    apply Prod.ext <;> simp
  calc
    f p = f (p.1 • (1, 0) + p.2 • (0, 1)) := congrArg f hp
    _ = f (1, 0) * p.1 + f (0, 1) * p.2 := by
      simp only [map_add, map_smul, smul_eq_mul]
      ring

theorem planar_dual_direction_nonzero (f : StrongDual ℝ (ℝ × ℝ)) (hf : f ≠ 0) :
    (f (1, 0), f (0, 1)) ≠ (0 : ℝ × ℝ) := by
  intro hz
  apply hf
  apply ContinuousLinearMap.ext
  intro p
  have hx : f (1, 0) = 0 := congrArg Prod.fst hz
  have hy : f (0, 1) = 0 := congrArg Prod.snd hz
  rw [planar_dual_coordinates, hx, hy]
  simp

end Ununfoldability.Vertex

end
