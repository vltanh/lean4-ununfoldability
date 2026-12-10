module

public import Ununfoldability.Vertex.SevenFaceSurface
public import Mathlib.Topology.Algebra.GroupWithZero

@[expose] public section

noncomputable section

/-!
# A direct radial sphere map for the two-tetrahedron construction

The radial gauge is the minimum of two explicit maxima of linear forms.
Each maximum is positive away from zero. The resulting function is
continuous and positively homogeneous even though its unit sublevel set
is a nonconvex union. Its unit level is explicitly homeomorphic to the
ordinary Euclidean sphere. No convex-frontier theorem is applied to a
nonconvex set. Uncompiled draft.
-/

namespace Ununfoldability.Vertex.SevenFace

open Set Minima

def spaceNormSq (p : Space) : ℝ := p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2

def spaceLength (p : Space) : ℝ := Real.sqrt (spaceNormSq p)

theorem mem_standardSphere_iff (p : Space) :
    p ∈ standardSphere ↔ spaceNormSq p = 1 := by
  simp [standardSphere, spaceNormSq, Fin.sum_univ_succ, add_assoc]

theorem spaceNormSq_nonneg (p : Space) : 0 ≤ spaceNormSq p := by
  dsimp [spaceNormSq]
  positivity

theorem spaceNormSq_smul (t : ℝ) (p : Space) :
    spaceNormSq (t • p) = t ^ 2 * spaceNormSq p := by
  dsimp [spaceNormSq]
  ring

theorem spaceLength_sq (p : Space) : spaceLength p ^ 2 = spaceNormSq p :=
  Real.sq_sqrt (spaceNormSq_nonneg p)

theorem spaceLength_nonneg (p : Space) : 0 ≤ spaceLength p := Real.sqrt_nonneg _

theorem spaceLength_pos {p : Space} (hp : p ≠ 0) : 0 < spaceLength p := by
  apply Real.sqrt_pos.mpr
  by_contra h
  have hs : spaceNormSq p ≤ 0 := le_of_not_gt h
  dsimp [spaceNormSq] at hs
  have h0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
  have h1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
  have h2 : p 2 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]
  apply hp
  funext i
  fin_cases i <;> simp [h0, h1, h2]

theorem spaceLength_smul_nonneg {t : ℝ} (ht : 0 ≤ t) (p : Space) :
    spaceLength (t • p) = t * spaceLength p := by
  have hs : spaceLength (t • p) ^ 2 = (t * spaceLength p) ^ 2 := by
    rw [spaceLength_sq, spaceNormSq_smul, mul_pow, spaceLength_sq]
  have hleft := spaceLength_nonneg (t • p)
  have hright := mul_nonneg ht (spaceLength_nonneg p)
  nlinarith

theorem continuous_spaceLength : Continuous spaceLength := by
  change Continuous (fun p : Space => Real.sqrt (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2))
  fun_prop

/-- Radial normalization for an arbitrary continuous positive homogeneous
function positive away from zero. All inverse and continuity laws are
proved from those primitive analytic properties. -/
def radialLevelHomeomorph (center : Space) (g : Space → ℝ)
    (hgcont : Continuous g)
    (hgpos : ∀ p, p ≠ 0 → 0 < g p)
    (hgsmul : ∀ (t : ℝ), 0 ≤ t → ∀ p, g (t • p) = t * g p) :
    ↥{p : Space | g (p - center) = 1} ≃ₜ ↥standardSphere := by
  have hgzero : g 0 = 0 := by simpa using hgsmul 0 (by norm_num) (0 : Space)
  have hlevelne (p : ↥{p : Space | g (p - center) = 1}) :
      (p : Space) - center ≠ 0 := by
    intro h
    have hp := p.property
    change g ((p : Space) - center) = 1 at hp
    rw [h, hgzero] at hp
    norm_num at hp
  have hlevelLength (p : ↥{p : Space | g (p - center) = 1}) :
      0 < spaceLength ((p : Space) - center) := spaceLength_pos (hlevelne p)
  have hspherene (p : ↥standardSphere) : (p : Space) ≠ 0 := by
    intro h
    have hp := (mem_standardSphere_iff (p : Space)).mp p.property
    rw [h] at hp
    norm_num [spaceNormSq] at hp
  have hsphereLength (p : ↥standardSphere) : spaceLength (p : Space) = 1 := by
    dsimp [spaceLength]
    rw [(mem_standardSphere_iff (p : Space)).mp p.property]
    norm_num
  refine {
    toFun := fun p => ⟨(spaceLength ((p : Space) - center))⁻¹ • ((p : Space) - center), ?_⟩
    invFun := fun p => ⟨(g (p : Space))⁻¹ • (p : Space) + center, ?_⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · apply (mem_standardSphere_iff _).mpr
    rw [spaceNormSq_smul, ← spaceLength_sq ((p : Space) - center)]
    field_simp [ne_of_gt (hlevelLength p)]
  · change g (((g (p : Space))⁻¹ • (p : Space) + center) - center) = 1
    simpa [ne_of_gt (hgpos p (hspherene p))] using
      hgsmul (g (p : Space))⁻¹ (inv_nonneg.mpr (hgpos p (hspherene p)).le) (p : Space)
  · intro p
    apply Subtype.ext
    change (g ((spaceLength ((p : Space) - center))⁻¹ • ((p : Space) - center)))⁻¹ •
        ((spaceLength ((p : Space) - center))⁻¹ • ((p : Space) - center)) + center = p
    have hscale : g ((spaceLength ((p : Space) - center))⁻¹ • ((p : Space) - center)) =
        (spaceLength ((p : Space) - center))⁻¹ := by
      rw [hgsmul _ (inv_nonneg.mpr (hlevelLength p).le), p.property, mul_one]
    rw [hscale, inv_inv, smul_smul, mul_inv_cancel₀ (ne_of_gt (hlevelLength p)), one_smul]
    exact sub_add_cancel (p : Space) center
  · intro p
    apply Subtype.ext
    change (spaceLength (((g (p : Space))⁻¹ • (p : Space) + center) - center))⁻¹ •
        (((g (p : Space))⁻¹ • (p : Space) + center) - center) = p
    have hcancel : ((g (p : Space))⁻¹ • (p : Space) + center) - center =
        (g (p : Space))⁻¹ • (p : Space) := by simp
    rw [hcancel, spaceLength_smul_nonneg (inv_nonneg.mpr (hgpos p (hspherene p)).le),
      hsphereLength p, mul_one, inv_inv, smul_smul,
      mul_inv_cancel₀ (ne_of_gt (hgpos p (hspherene p))), one_smul]
  · apply Continuous.subtype_mk
    have hdiff : Continuous (fun p : ↥{p : Space | g (p - center) = 1} =>
        (p : Space) - center) := continuous_subtype_val.sub continuous_const
    exact ((continuous_spaceLength.comp hdiff).inv₀
      fun p => ne_of_gt (hlevelLength p)).smul hdiff
  · apply Continuous.subtype_mk
    have hproj : Continuous (fun p : ↥standardSphere => g (p : Space)) :=
      hgcont.comp continuous_subtype_val
    have hne (p : ↥standardSphere) : g (p : Space) ≠ 0 := ne_of_gt (hgpos p (hspherene p))
    exact ((hproj.inv₀ hne).smul continuous_subtype_val).add continuous_const

def coordinateSum (p : Space) : ℝ := p 0 + p 1 + p 2

def bottomForm (p : Space) : ℝ := -coordinateSum p / 8

def slopingForm (i : Fin 3) (p : Space) : ℝ :=
  (3 * coordinateSum p - 8 * p i) / 11

def tetraGaugeU (p : Space) : ℝ :=
  max (bottomForm p) (max (slopingForm 0 p) (max (slopingForm 1 p) (slopingForm 2 p)))

def tetraGaugeV (p : Space) : ℝ :=
  max (bottomForm p) (max (p 0) (max (p 1) (p 2)))

def unionGauge (p : Space) : ℝ := min (tetraGaugeU p) (tetraGaugeV p)

def rawCenter : Space := ![-1, -1, -1]

theorem bottomForm_smul (t : ℝ) (p : Space) : bottomForm (t • p) = t * bottomForm p := by
  dsimp [bottomForm, coordinateSum]
  ring

theorem slopingForm_smul (t : ℝ) (i : Fin 3) (p : Space) :
    slopingForm i (t • p) = t * slopingForm i p := by
  dsimp [slopingForm, coordinateSum]
  ring

theorem tetraGaugeU_smul (t : ℝ) (ht : 0 ≤ t) (p : Space) :
    tetraGaugeU (t • p) = t * tetraGaugeU p := by
  dsimp [tetraGaugeU]
  rw [bottomForm_smul, slopingForm_smul, slopingForm_smul, slopingForm_smul]
  simp only [mul_max_of_nonneg _ _ ht]

theorem tetraGaugeV_smul (t : ℝ) (ht : 0 ≤ t) (p : Space) :
    tetraGaugeV (t • p) = t * tetraGaugeV p := by
  dsimp [tetraGaugeV]
  rw [bottomForm_smul]
  simp only [Pi.smul_apply, smul_eq_mul, mul_max_of_nonneg _ _ ht]

theorem unionGauge_smul (t : ℝ) (ht : 0 ≤ t) (p : Space) :
    unionGauge (t • p) = t * unionGauge p := by
  change min (tetraGaugeU (t • p)) (tetraGaugeV (t • p)) =
    t * min (tetraGaugeU p) (tetraGaugeV p)
  rw [tetraGaugeU_smul t ht, tetraGaugeV_smul t ht, mul_min_of_nonneg _ _ ht]

theorem continuous_unionGauge : Continuous unionGauge := by
  unfold unionGauge tetraGaugeU tetraGaugeV bottomForm slopingForm coordinateSum
  fun_prop

theorem tetraGaugeU_pos (p : Space) (hp : p ≠ 0) : 0 < tetraGaugeU p := by
  by_contra h
  have hle := le_of_not_gt h
  change max (bottomForm p)
    (max (slopingForm 0 p) (max (slopingForm 1 p) (slopingForm 2 p))) ≤ 0 at hle
  rcases max_le_iff.mp hle with ⟨hb, hs⟩
  rcases max_le_iff.mp hs with ⟨h0, hs⟩
  rcases max_le_iff.mp hs with ⟨h1, h2⟩
  dsimp [bottomForm, slopingForm, coordinateSum] at hb h0 h1 h2
  apply hp
  funext i
  fin_cases i
  · change p 0 = 0
    linarith
  · change p 1 = 0
    linarith
  · change p 2 = 0
    linarith

theorem tetraGaugeV_pos (p : Space) (hp : p ≠ 0) : 0 < tetraGaugeV p := by
  by_contra h
  have hle := le_of_not_gt h
  change max (bottomForm p) (max (p 0) (max (p 1) (p 2))) ≤ 0 at hle
  rcases max_le_iff.mp hle with ⟨hb, hs⟩
  rcases max_le_iff.mp hs with ⟨h0, hs⟩
  rcases max_le_iff.mp hs with ⟨h1, h2⟩
  dsimp [bottomForm, coordinateSum] at hb
  apply hp
  funext i
  fin_cases i
  · change p 0 = 0
    linarith
  · change p 1 = 0
    linarith
  · change p 2 = 0
    linarith

theorem unionGauge_pos (p : Space) (hp : p ≠ 0) : 0 < unionGauge p :=
  lt_min (tetraGaugeU_pos p hp) (tetraGaugeV_pos p hp)

def rawRadialCarrier : Set Space := {p | unionGauge (p - rawCenter) = 1}

def spatialSlope (i : Fin 3) (p : Space) : ℝ := 8 * p i - 3 * coordinateSum p

theorem tetraGaugeU_center_le_iff (p : Space) :
    tetraGaugeU (p - rawCenter) ≤ 1 ↔
      -11 ≤ coordinateSum p ∧ -10 ≤ spatialSlope 0 p ∧
        -10 ≤ spatialSlope 1 p ∧ -10 ≤ spatialSlope 2 p := by
  simp only [tetraGaugeU, max_le_iff]
  dsimp [bottomForm, slopingForm, rawCenter, coordinateSum, spatialSlope]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem tetraGaugeV_center_le_iff (p : Space) :
    tetraGaugeV (p - rawCenter) ≤ 1 ↔
      -11 ≤ coordinateSum p ∧ p 0 ≤ 0 ∧ p 1 ≤ 0 ∧ p 2 ≤ 0 := by
  simp only [tetraGaugeV, max_le_iff]
  dsimp [bottomForm, rawCenter, coordinateSum]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem tetraGaugeU_center_ge_iff (p : Space) :
    1 ≤ tetraGaugeU (p - rawCenter) ↔
      coordinateSum p ≤ -11 ∨ spatialSlope 0 p ≤ -10 ∨
        spatialSlope 1 p ≤ -10 ∨ spatialSlope 2 p ≤ -10 := by
  simp only [tetraGaugeU, le_max_iff]
  dsimp [bottomForm, slopingForm, rawCenter, coordinateSum, spatialSlope]
  constructor <;> rintro (h | h | h | h)
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · exact Or.inr (Or.inr (Or.inr (by linarith)))
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · exact Or.inr (Or.inr (Or.inr (by linarith)))

theorem tetraGaugeV_center_ge_iff (p : Space) :
    1 ≤ tetraGaugeV (p - rawCenter) ↔
      coordinateSum p ≤ -11 ∨ 0 ≤ p 0 ∨ 0 ≤ p 1 ∨ 0 ≤ p 2 := by
  simp only [tetraGaugeV, le_max_iff]
  dsimp [bottomForm, rawCenter, coordinateSum]
  constructor <;> rintro (h | h | h | h)
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · exact Or.inr (Or.inr (Or.inr (by linarith)))
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · exact Or.inr (Or.inr (Or.inr (by linarith)))

theorem unionGauge_eq_one_iff (p : Space) :
    unionGauge (p - rawCenter) = 1 ↔
      1 ≤ tetraGaugeU (p - rawCenter) ∧ 1 ≤ tetraGaugeV (p - rawCenter) ∧
        (tetraGaugeU (p - rawCenter) ≤ 1 ∨ tetraGaugeV (p - rawCenter) ≤ 1) := by
  change min _ _ = 1 ↔ _
  constructor
  · intro h
    exact ⟨(le_min_iff.mp h.ge).1, (le_min_iff.mp h.ge).2, min_le_iff.mp h.le⟩
  · rintro ⟨hu, hv, h | h⟩
    · exact le_antisymm ((min_le_left _ _).trans h) (le_min hu hv)
    · exact le_antisymm ((min_le_right _ _).trans h) (le_min hu hv)

/-- The unit level of the explicit two-tetrahedron gauge is an embedded
topological sphere, with a fully exhibited radial homeomorphism. -/
def rawRadialCarrier_sphere : ↥rawRadialCarrier ≃ₜ ↥standardSphere :=
  radialLevelHomeomorph rawCenter unionGauge continuous_unionGauge unionGauge_pos unionGauge_smul

end Ununfoldability.Vertex.SevenFace

end
