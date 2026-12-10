module

public import Ununfoldability.Vertex.SevenFacePentagon

@[expose] public section

noncomputable section

/-!
# The seven-face example: an algebraic obstruction at an `X` hinge

At the reflex corner `(-2,-8)` the pentagon omits the narrow cone
`4 * |x| ≤ y`, in coordinates based at that corner.  Two vectors in this
cone satisfy a squared dot-product inequality.  The two original incident
edges of the neighboring kite violate that inequality strictly.  Thus the
usual angle-sum argument is replaced by polynomial identities and an
actual local interior-overlap argument.  Uncompiled draft.
-/

namespace Ununfoldability.Vertex.SevenFace

open Set

theorem mem_pentagonBottom_iff (p : Plane) :
    p ∈ halfspaceRegion pentagonBottomRows ↔
      -9 ≤ p.2 ∧ 11 * p.2 ≤ p.1 - 86 ∧ 11 * p.2 ≤ -p.1 - 90 := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    norm_num [pentagonBottomRows] at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i <;> dsimp [pentagonBottomRows] <;> linarith

theorem mem_pentagonRight_iff (p : Plane) :
    p ∈ halfspaceRegion pentagonRightRows ↔
      p.1 + p.2 ≤ 0 ∧ p.2 ≤ 4 * p.1 ∧ -p.1 - 90 ≤ 11 * p.2 := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    norm_num [pentagonRightRows] at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i <;> dsimp [pentagonRightRows] <;> linarith

theorem mem_pentagonLeft_iff (p : Plane) :
    p ∈ halfspaceRegion pentagonLeftRows ↔
      p.1 - 86 ≤ 11 * p.2 ∧ 4 * p.1 + p.2 ≤ -16 ∧ p.2 - p.1 ≤ 4 := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    norm_num [pentagonLeftRows] at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i <;> dsimp [pentagonLeftRows] <;> linarith

/-- A second exact description: three outer bounds and the two sides of
the removed triangular notch. -/
theorem mem_pentagonRegion_iff (p : Plane) :
    p ∈ pentagonRegion ↔
      -9 ≤ p.2 ∧ p.1 + p.2 ≤ 0 ∧ p.2 - p.1 ≤ 4 ∧
        (p.2 ≤ 4 * p.1 ∨ 4 * p.1 + p.2 ≤ -16) := by
  change (p ∈ halfspaceRegion pentagonBottomRows ∨
    p ∈ halfspaceRegion pentagonRightRows) ∨
    p ∈ halfspaceRegion pentagonLeftRows ↔ _
  rw [mem_pentagonBottom_iff, mem_pentagonRight_iff, mem_pentagonLeft_iff]
  constructor
  · rintro ((⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩) | ⟨h0, h1, h2⟩)
    · refine ⟨h0, by linarith, by linarith, ?_⟩
      rcases le_total p.1 (-2) with hx | hx
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · exact ⟨by linarith, h0, by linarith, Or.inl h1⟩
    · exact ⟨by linarith, by linarith, h2, Or.inr h1⟩
  · rintro ⟨hb, hr, hl, hn | hn⟩
    · by_cases hu : -p.1 - 90 ≤ 11 * p.2
      · exact Or.inl (Or.inr ⟨hr, hn, hu⟩)
      · left
        left
        refine ⟨hb, ?_, by linarith⟩
        rcases le_total p.1 (-2) with hx | hx <;> linarith
    · by_cases hu : p.1 - 86 ≤ 11 * p.2
      · exact Or.inr ⟨hu, hn, hl⟩
      · left
        left
        refine ⟨hb, by linarith, ?_⟩
        rcases le_total p.1 (-2) with hx | hx <;> linarith

theorem mem_interior_pentagon_of_strict {p : Plane}
    (hb : -9 < p.2) (hr : p.1 + p.2 < 0) (hl : p.2 - p.1 < 4)
    (hn : p.2 < 4 * p.1 ∨ 4 * p.1 + p.2 < -16) :
    p ∈ interior pentagonRegion := by
  let U : Set Plane := {q | -9 < q.2 ∧ q.1 + q.2 < 0 ∧ q.2 - q.1 < 4 ∧
    (q.2 < 4 * q.1 ∨ 4 * q.1 + q.2 < -16)}
  have ho : IsOpen U := by
    exact (isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt (f := fun q : Plane => q.1 + q.2) (by fun_prop) continuous_const).inter
        ((isOpen_lt (f := fun q : Plane => q.2 - q.1) (by fun_prop) continuous_const).inter
          ((isOpen_lt (g := fun q : Plane => 4 * q.1) continuous_snd (by fun_prop)).union
            (isOpen_lt (f := fun q : Plane => 4 * q.1 + q.2) (by fun_prop) continuous_const))))
  have hsub : U ⊆ pentagonRegion := by
    rintro q ⟨h0, h1, h2, h3⟩
    exact (mem_pentagonRegion_iff q).mpr
      ⟨h0.le, h1.le, h2.le, h3.imp le_of_lt le_of_lt⟩
  exact interior_maximal hsub ho ⟨hb, hr, hl, hn⟩

def narrowCone : Set Plane := {p | 4 * |p.1| ≤ p.2}

/-- An original incident segment of a disjoint regular closed face has
direction in the actual missing cone at the pentagon's reflex corner. -/
theorem ray_mem_narrowCone_of_disjoint {B : Set Plane} {q : Plane}
    (hB : closure (interior B) = B)
    (hsegment : segment ℝ pentagonX (pentagonX + q) ⊆ B)
    (hdis : Disjoint (interior pentagonRegion) (interior B)) :
    q ∈ narrowCone := by
  by_contra hq
  have hstrict : q.2 < 4 * |q.1| := lt_of_not_ge hq
  let den : ℝ := 2 * (|q.1| + |q.2| + 1)
  let t : ℝ := 1 / den
  have hden : 0 < den := by dsimp [den]; positivity
  have ht : 0 < t := one_div_pos.mpr hden
  have ht1 : t ≤ 1 := by
    apply (div_le_one hden).mpr
    dsimp [den]
    nlinarith [abs_nonneg q.1, abs_nonneg q.2]
  have htd : t * den = 1 := by
    exact div_mul_cancel₀ _ (ne_of_gt hden)
  have hxlo := mul_le_mul_of_nonneg_left (neg_abs_le q.1) ht.le
  have hxhi := mul_le_mul_of_nonneg_left (le_abs_self q.1) ht.le
  have hylo := mul_le_mul_of_nonneg_left (neg_abs_le q.2) ht.le
  have hyhi := mul_le_mul_of_nonneg_left (le_abs_self q.2) ht.le
  have hxabs := mul_nonneg ht.le (abs_nonneg q.1)
  have hyabs := mul_nonneg ht.le (abs_nonneg q.2)
  have hsmall : t * (|q.1| + |q.2|) < 1 := by
    dsimp [den] at htd
    nlinarith
  let p : Plane := pentagonX + t • q
  have hpB : p ∈ B := by
    apply hsegment
    refine ⟨1 - t, t, by linarith, ht.le, by ring, ?_⟩
    apply Prod.ext <;> dsimp [p] <;> ring
  have hpD : p ∈ interior pentagonRegion := by
    apply mem_interior_pentagon_of_strict
    · dsimp [p, pentagonX]
      nlinarith
    · dsimp [p, pentagonX]
      nlinarith
    · dsimp [p, pentagonX]
      nlinarith
    · rcases le_total 0 q.1 with hx | hx
      · left
        rw [abs_of_nonneg hx] at hstrict
        have hm := mul_lt_mul_of_pos_left hstrict ht
        dsimp [p, pentagonX]
        nlinarith
      · right
        rw [abs_of_nonpos hx] at hstrict
        have hm := mul_lt_mul_of_pos_left hstrict ht
        dsimp [p, pentagonX]
        nlinarith
  obtain ⟨p', hp', hpB'⟩ := interior_overlap_of_mem_regularClosed hB hpD hpB
  exact Set.disjoint_left.mp hdis hp' hpB'

def planeDot (p q : Plane) : ℝ := p.1 * q.1 + p.2 * q.2

def planeNormSq (p : Plane) : ℝ := p.1 ^ 2 + p.2 ^ 2

def planeDet (p q : Plane) : ℝ := p.1 * q.2 - p.2 * q.1

theorem dot_sq_add_det_sq (p q : Plane) :
    planeDot p q ^ 2 + planeDet p q ^ 2 = planeNormSq p * planeNormSq q := by
  dsimp [planeDot, planeDet, planeNormSq]
  ring

/-- The exact cosine bound for the narrow cone, proved without angles. -/
theorem narrowCone_dot_bound {p q : Plane} (hp : p ∈ narrowCone) (hq : q ∈ narrowCone) :
    225 * (planeNormSq p * planeNormSq q) ≤ 289 * planeDot p q ^ 2 := by
  have hp_sub : 0 ≤ p.2 - 4 * p.1 := by
    have := le_abs_self p.1
    change 4 * |p.1| ≤ p.2 at hp
    linarith
  have hp_add : 0 ≤ p.2 + 4 * p.1 := by
    have := neg_le_abs p.1
    change 4 * |p.1| ≤ p.2 at hp
    linarith
  have hq_sub : 0 ≤ q.2 - 4 * q.1 := by
    have := le_abs_self q.1
    change 4 * |q.1| ≤ q.2 at hq
    linarith
  have hq_add : 0 ≤ q.2 + 4 * q.1 := by
    have := neg_le_abs q.1
    change 4 * |q.1| ≤ q.2 at hq
    linarith
  have hAC := mul_nonneg hp_sub hq_sub
  have hAD := mul_nonneg hp_sub hq_add
  have hBC := mul_nonneg hp_add hq_sub
  have hBD := mul_nonneg hp_add hq_add
  have hminus : 0 ≤ 8 * planeDot p q - 15 * planeDet p q := by
    dsimp [planeDot, planeDet]
    nlinarith
  have hplus : 0 ≤ 8 * planeDot p q + 15 * planeDet p q := by
    dsimp [planeDot, planeDet]
    nlinarith
  have hproduct := mul_nonneg hminus hplus
  have hid := dot_sq_add_det_sq p q
  nlinarith

/-- The actual adjacent kite edges have squared lengths `1100`, `68`,
and dot product `240`.  No orientation can fit both in the missing cone. -/
theorem kite_edge_vectors_not_both_in_narrowCone {p q : Plane}
    (hp : planeNormSq p = 1100) (hq : planeNormSq q = 68)
    (hpq : planeDot p q = 240) :
    ¬ (p ∈ narrowCone ∧ q ∈ narrowCone) := by
  rintro ⟨hp', hq'⟩
  have h := narrowCone_dot_bound hp' hq'
  rw [hp, hq, hpq] at h
  norm_num at h

/-- A fully geometric form of the `X`-hinge obstruction: the two actual
incident segments and their distance data force interior overlap. -/
theorem pentagon_overlaps_kite_incident_edges (B : Set Plane)
    (hB : closure (interior B) = B) (p q : Plane)
    (hpseg : segment ℝ pentagonX (pentagonX + p) ⊆ B)
    (hqseg : segment ℝ pentagonX (pentagonX + q) ⊆ B)
    (hp : planeNormSq p = 1100) (hq : planeNormSq q = 68)
    (hpq : planeDot p q = 240) :
    (interior pentagonRegion ∩ interior B).Nonempty := by
  by_contra hn
  have hdis : Disjoint (interior pentagonRegion) (interior B) := by
    rw [Set.disjoint_left]
    exact fun z hz hz' => hn ⟨z, hz, hz'⟩
  exact kite_edge_vectors_not_both_in_narrowCone hp hq hpq
    ⟨ray_mem_narrowCone_of_disjoint hB hpseg hdis,
      ray_mem_narrowCone_of_disjoint hB hqseg hdis⟩

end Ununfoldability.Vertex.SevenFace

end
