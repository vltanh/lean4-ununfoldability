module

public import Ununfoldability.Vertex.SevenFaceRadial
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

noncomputable section

/-!
# Exact spatial face regions of the seven-face construction

The canonical charts are inverted explicitly. Their images are described
by linear plane and halfspace equations, so the spatial carrier and common
cells can be compared with the two-tetrahedron radial level without a
geometric validity assumption. Uncompiled draft.
-/

namespace Ununfoldability.Vertex.SevenFace

open Set Minima
open scoped BigOperators

def cycleSpace (i : Fin 3) : Space ≃ₗ[ℝ] Space where
  toFun p := match i.val with
    | 0 => p
    | 1 => ![p 2, p 0, p 1]
    | _ => ![p 1, p 2, p 0]
  invFun p := match i.val with
    | 0 => p
    | 1 => ![p 1, p 2, p 0]
    | _ => ![p 2, p 0, p 1]
  left_inv p := by fin_cases i <;> funext j <;> fin_cases j <;> rfl
  right_inv p := by fin_cases i <;> funext j <;> fin_cases j <;> rfl
  map_add' p q := by fin_cases i <;> funext j <;> fin_cases j <;> rfl
  map_smul' r p := by fin_cases i <;> funext j <;> fin_cases j <;> rfl

theorem cycleSpace_mem_image (i : Fin 3) (S : Set Space) (p : Space) :
    p ∈ cycleSpace i '' S ↔ (cycleSpace i).symm p ∈ S := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa using hq
  · intro h
    exact ⟨(cycleSpace i).symm p, h, (cycleSpace i).apply_symm_apply p⟩

def canonicalLightChart : Plane →ᵃ[ℝ] Space :=
  spatialFrameChart ![-2, 0, 0] ![0, -1 / 2, 1 / 2]
    ![3 / kiteHeight, 5 / (2 * kiteHeight), 5 / (2 * kiteHeight)]

def canonicalDarkChart : Plane →ᵃ[ℝ] Space :=
  spatialFrameChart ![0, 0, -2] ![0, 1 / 2, -1 / 2] ![0, 1 / 2, 1 / 2]

def canonicalBaseChart : Plane →ᵃ[ℝ] Space :=
  spatialFrameChart ![-11, 0, 0] ![1 / 2, -1 / 2, 0]
    ![1 / (2 * rootThree), 1 / (2 * rootThree), -1 / rootThree]

def lightInverse (p : Space) : Plane :=
  (p 2 - p 1, kiteHeight * ((p 1 + p 2) / 5))

def darkInverse (p : Space) : Plane := (p 1 - p 2 - 2, p 1 + p 2 + 2)

def LightSlice (x y z : ℝ) : Prop :=
  5 * x - 3 * y - 3 * z = -10 ∧
    -10 ≤ 2 * y - 3 * z ∧ -10 ≤ 2 * z - 3 * y ∧ (0 ≤ y ∨ 0 ≤ z)

def DarkSlice (y z : ℝ) : Prop :=
  y ≤ 0 ∧ z ≤ 0 ∧ -11 ≤ y + z ∧
    (5 * y - 3 * z ≤ -10 ∨ 5 * z - 3 * y ≤ -10)

def rawLightRegion : Set Space := {p | LightSlice (p 0) (p 1) (p 2)}
def rawDarkRegion : Set Space := {p | p 0 = 0 ∧ DarkSlice (p 1) (p 2)}
def rawBaseRegion : Set Space :=
  {p | p 0 + p 1 + p 2 = -11 ∧ p 0 ≤ 0 ∧ p 1 ≤ 0 ∧ p 2 ≤ 0}

theorem normalized_kite_iff (u v : ℝ) :
    (u, kiteHeight * v) ∈ kiteRegion ↔
      v + u ≤ 4 ∧ v - u ≤ 4 ∧ (0 ≤ 5 * v + u ∨ 0 ≤ 5 * v - u) := by
  change (-kiteHeight * |u| ≤ 5 * (kiteHeight * v) ∧
    kiteHeight * v + kiteHeight * |u| ≤ 4 * kiteHeight) ↔ _
  rw [show -kiteHeight * |u| = kiteHeight * (-|u|) by ring,
    show 5 * (kiteHeight * v) = kiteHeight * (5 * v) by ring,
    show kiteHeight * v + kiteHeight * |u| = kiteHeight * (v + |u|) by ring,
    show 4 * kiteHeight = kiteHeight * 4 by ring,
    mul_le_mul_iff_of_pos_left kiteHeight_pos, mul_le_mul_iff_of_pos_left kiteHeight_pos]
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨h1, by linarith, Or.inl (by linarith)⟩
    · rintro ⟨h0, h1, h2 | h2⟩ <;> exact ⟨by linarith, h0⟩
  · rw [abs_of_nonpos hu]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨by linarith, by linarith, Or.inr (by linarith)⟩
    · rintro ⟨h0, h1, h2 | h2⟩ <;> exact ⟨by linarith, by linarith⟩

theorem lightSlice_iff (p : Space) :
    p ∈ rawLightRegion ↔
      5 * p 0 - 3 * p 1 - 3 * p 2 = -10 ∧ lightInverse p ∈ kiteRegion := by
  change LightSlice (p 0) (p 1) (p 2) ↔ _
  dsimp [LightSlice, lightInverse]
  rw [normalized_kite_iff]
  constructor
  · rintro ⟨hplane, h0, h1, h2⟩
    refine ⟨hplane, by linarith, by linarith, ?_⟩
    rcases h2 with hy | hz
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rintro ⟨hplane, h0, h1, h2⟩
    refine ⟨hplane, by linarith, by linarith, ?_⟩
    rcases h2 with hz | hy
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)

theorem darkSlice_iff (p : Space) :
    p ∈ rawDarkRegion ↔ p 0 = 0 ∧ darkInverse p ∈ pentagonRegion := by
  change (p 0 = 0 ∧ DarkSlice (p 1) (p 2)) ↔ _
  dsimp [DarkSlice, darkInverse]
  rw [mem_pentagonRegion_iff]
  constructor
  · rintro ⟨hplane, hy, hz, hs, hn⟩
    refine ⟨hplane, by linarith, by linarith, by linarith, ?_⟩
    rcases hn with hn | hn
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rintro ⟨hplane, hs, hy, hz, hn⟩
    refine ⟨hplane, by linarith, by linarith, by linarith, ?_⟩
    rcases hn with hn | hn
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)

theorem lightInverse_chart (p : Plane) : lightInverse (canonicalLightChart p) = p := by
  apply Prod.ext <;> dsimp [lightInverse, canonicalLightChart, spatialFrameChart] <;>
    field_simp [ne_of_gt kiteHeight_pos] <;> ring

theorem canonicalLightChart_inverse (p : Space)
    (hplane : 5 * p 0 - 3 * p 1 - 3 * p 2 = -10) :
    canonicalLightChart (lightInverse p) = p := by
  have hx : p 0 = (3 * p 1 + 3 * p 2 - 10) / 5 := by linarith
  funext i
  fin_cases i <;> simp [canonicalLightChart, lightInverse, hx] <;>
    field_simp [ne_of_gt kiteHeight_pos] <;> ring

theorem canonicalLightChart_image : canonicalLightChart '' kiteRegion = rawLightRegion := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    apply (lightSlice_iff _).mpr
    refine ⟨?_, ?_⟩
    · dsimp [canonicalLightChart, spatialFrameChart]
      field_simp [ne_of_gt kiteHeight_pos]
      ring
    · rwa [lightInverse_chart]
  · intro hp
    obtain ⟨hplane, hshape⟩ := (lightSlice_iff p).mp hp
    exact ⟨lightInverse p, hshape, canonicalLightChart_inverse p hplane⟩

theorem darkInverse_chart (p : Plane) : darkInverse (canonicalDarkChart p) = p := by
  apply Prod.ext <;> dsimp [darkInverse, canonicalDarkChart, spatialFrameChart] <;> ring

theorem canonicalDarkChart_inverse (p : Space) (hplane : p 0 = 0) :
    canonicalDarkChart (darkInverse p) = p := by
  funext i
  fin_cases i <;> simp [canonicalDarkChart, darkInverse, hplane] <;> ring

theorem canonicalDarkChart_image : canonicalDarkChart '' pentagonRegion = rawDarkRegion := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    apply (darkSlice_iff _).mpr
    refine ⟨by dsimp [canonicalDarkChart, spatialFrameChart]; ring, ?_⟩
    rwa [darkInverse_chart]
  · intro hp
    obtain ⟨hplane, hshape⟩ := (darkSlice_iff p).mp hp
    exact ⟨darkInverse p, hshape, canonicalDarkChart_inverse p hplane⟩

theorem rawBaseRegion_convex : Convex ℝ rawBaseRegion := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨hp, hp0, hp1, hp2⟩
  rcases hq with ⟨hq, hq0, hq1, hq2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change a * p 0 + b * q 0 + (a * p 1 + b * q 1) + (a * p 2 + b * q 2) = -11
    linear_combination a * hp + b * hq + (-11) * hab
  · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hp0)
      (mul_nonpos_of_nonneg_of_nonpos hb hq0)
  · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hp1)
      (mul_nonpos_of_nonneg_of_nonpos hb hq1)
  · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hp2)
      (mul_nonpos_of_nonneg_of_nonpos hb hq2)

theorem rawBaseRegion_eq_hull :
    rawBaseRegion = convexHull ℝ {rawPoint 7, rawPoint 8, rawPoint 9} := by
  apply Set.Subset.antisymm
  · intro p hp
    let z : Fin 3 → Space := ![rawPoint 7, rawPoint 8, rawPoint 9]
    let w : Fin 3 → ℝ := fun i => -p i / 11
    have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
      intro i _
      fin_cases i <;> dsimp [w] <;> linarith [hp.2.1, hp.2.2.1, hp.2.2.2]
    have hsum : ∑ i : Fin 3, w i = 1 := by
      simp [w, Fin.sum_univ_succ]
      linarith [hp.1]
    have hz : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        z i ∈ convexHull ℝ {rawPoint 7, rawPoint 8, rawPoint 9} := by
      intro i _
      apply subset_convexHull ℝ
      fin_cases i <;> simp [z]
    have hm := (convex_convexHull ℝ {rawPoint 7, rawPoint 8, rawPoint 9}).sum_mem hw hsum hz
    have heq : (∑ i : Fin 3, w i • z i) = p := by
      funext j
      fin_cases j <;> simp [w, z, rawPoint, Fin.sum_univ_succ] <;> ring
    rwa [heq] at hm
  · apply convexHull_min ?_ rawBaseRegion_convex
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num [rawBaseRegion, rawPoint]

theorem canonicalBaseChart_image : canonicalBaseChart '' baseRegion = rawBaseRegion := by
  rw [baseRegion, canonicalBaseChart.image_convexHull, rawBaseRegion_eq_hull]
  have h0 : canonicalBaseChart (0, 0) = rawPoint 7 := by
    funext i
    fin_cases i <;> norm_num [canonicalBaseChart, rawPoint] <;> ring
  have h1 : canonicalBaseChart (22, 0) = rawPoint 8 := by
    funext i
    fin_cases i <;> norm_num [canonicalBaseChart, rawPoint] <;> ring
  have h2 : canonicalBaseChart (11, 11 * rootThree) = rawPoint 9 := by
    funext i
    fin_cases i <;> norm_num [canonicalBaseChart, rawPoint] <;>
      field_simp [ne_of_gt rootThree_pos] <;> ring
  simp [Set.image_insert_eq, h0, h1, h2]

def rawRegion (f : Fin 7) : Set Space := match f.val with
  | 0 => cycleSpace 0 '' rawLightRegion
  | 1 => cycleSpace 1 '' rawLightRegion
  | 2 => cycleSpace 2 '' rawLightRegion
  | 3 => cycleSpace 0 '' rawDarkRegion
  | 4 => cycleSpace 1 '' rawDarkRegion
  | 5 => cycleSpace 2 '' rawDarkRegion
  | _ => rawBaseRegion

def rawChart (f : Fin 7) : Plane →ᵃ[ℝ] Space := match f.val with
  | 0 => (cycleSpace 0).toAffineEquiv.toAffineMap.comp canonicalLightChart
  | 1 => (cycleSpace 1).toAffineEquiv.toAffineMap.comp canonicalLightChart
  | 2 => (cycleSpace 2).toAffineEquiv.toAffineMap.comp canonicalLightChart
  | 3 => (cycleSpace 0).toAffineEquiv.toAffineMap.comp canonicalDarkChart
  | 4 => (cycleSpace 1).toAffineEquiv.toAffineMap.comp canonicalDarkChart
  | 5 => (cycleSpace 2).toAffineEquiv.toAffineMap.comp canonicalDarkChart
  | _ => canonicalBaseChart

theorem rawChart_image (f : Fin 7) : rawChart f '' planarRegion f = rawRegion f := by
  fin_cases f
  · exact (Set.image_image (cycleSpace 0) canonicalLightChart kiteRegion).symm.trans
      (congrArg (fun S => cycleSpace 0 '' S) canonicalLightChart_image)
  · exact (Set.image_image (cycleSpace 1) canonicalLightChart kiteRegion).symm.trans
      (congrArg (fun S => cycleSpace 1 '' S) canonicalLightChart_image)
  · exact (Set.image_image (cycleSpace 2) canonicalLightChart kiteRegion).symm.trans
      (congrArg (fun S => cycleSpace 2 '' S) canonicalLightChart_image)
  · exact (Set.image_image (cycleSpace 0) canonicalDarkChart pentagonRegion).symm.trans
      (congrArg (fun S => cycleSpace 0 '' S) canonicalDarkChart_image)
  · exact (Set.image_image (cycleSpace 1) canonicalDarkChart pentagonRegion).symm.trans
      (congrArg (fun S => cycleSpace 1 '' S) canonicalDarkChart_image)
  · exact (Set.image_image (cycleSpace 2) canonicalDarkChart pentagonRegion).symm.trans
      (congrArg (fun S => cycleSpace 2 '' S) canonicalDarkChart_image)
  · exact canonicalBaseChart_image

def spatialScale : Space ≃ᵃ[ℝ] Space :=
  (LinearEquiv.smulOfNeZero ℝ Space rootTwo (ne_of_gt rootTwo_pos)).toAffineEquiv

@[simp] theorem spatialScale_apply (p : Space) : spatialScale p = rootTwo • p := rfl

theorem surfaceChart_eq_scale_rawChart (f : Fin 7) (p : Plane) :
    surfaceChart f p = spatialScale (rawChart f p) := by
  rw [spatialScale_apply]
  fin_cases f <;> funext i <;> fin_cases i <;>
    simp [surfaceChart, chartOrigin, chartU, chartV,
      rawChart, cycleSpace, canonicalLightChart, canonicalDarkChart, canonicalBaseChart] <;>
        field_simp [ne_of_gt kiteHeight_pos, ne_of_gt rootThree_pos] <;> ring

theorem surfaceChart_image (f : Fin 7) :
    surfaceChart f '' planarRegion f = spatialScale '' rawRegion f := by
  rw [← rawChart_image f, Set.image_image]
  exact Set.image_congr' (surfaceChart_eq_scale_rawChart f)

theorem mem_rawRegion_zero (p : Space) :
    p ∈ rawRegion 0 ↔ LightSlice (p 0) (p 1) (p 2) := by
  change p ∈ cycleSpace 0 '' rawLightRegion ↔ _
  rw [cycleSpace_mem_image]
  rfl

theorem mem_rawRegion_one (p : Space) :
    p ∈ rawRegion 1 ↔ LightSlice (p 1) (p 2) (p 0) := by
  change p ∈ cycleSpace 1 '' rawLightRegion ↔ _
  rw [cycleSpace_mem_image]
  rfl

theorem mem_rawRegion_two (p : Space) :
    p ∈ rawRegion 2 ↔ LightSlice (p 2) (p 0) (p 1) := by
  change p ∈ cycleSpace 2 '' rawLightRegion ↔ _
  rw [cycleSpace_mem_image]
  rfl

theorem mem_rawRegion_three (p : Space) :
    p ∈ rawRegion 3 ↔ p 0 = 0 ∧ DarkSlice (p 1) (p 2) := by
  change p ∈ cycleSpace 0 '' rawDarkRegion ↔ _
  rw [cycleSpace_mem_image]
  rfl

theorem mem_rawRegion_four (p : Space) :
    p ∈ rawRegion 4 ↔ p 1 = 0 ∧ DarkSlice (p 2) (p 0) := by
  change p ∈ cycleSpace 1 '' rawDarkRegion ↔ _
  rw [cycleSpace_mem_image]
  rfl

theorem mem_rawRegion_five (p : Space) :
    p ∈ rawRegion 5 ↔ p 2 = 0 ∧ DarkSlice (p 0) (p 1) := by
  change p ∈ cycleSpace 2 '' rawDarkRegion ↔ _
  rw [cycleSpace_mem_image]
  rfl

private theorem unionGauge_rotate (p q : Space)
    (h0 : q 0 = p 2) (h1 : q 1 = p 0) (h2 : q 2 = p 1) :
    unionGauge q = unionGauge p := by
  have hsum : coordinateSum q = coordinateSum p := by
    rw [coordinateSum, coordinateSum, h0, h1, h2]
    ac_rfl
  unfold unionGauge tetraGaugeU tetraGaugeV bottomForm slopingForm
  rw [hsum, h0, h1, h2]
  ac_rfl

theorem unionGauge_cycle_center (i : Fin 3) (p : Space) :
    unionGauge (cycleSpace i p - rawCenter) = unionGauge (p - rawCenter) := by
  fin_cases i
  · rfl
  · exact unionGauge_rotate _ _ rfl rfl rfl
  · exact (unionGauge_rotate (cycleSpace 1 p - rawCenter) _ rfl rfl rfl).trans
      (unionGauge_rotate _ _ rfl rfl rfl)

theorem rawLightRegion_subset_radial : rawLightRegion ⊆ rawRadialCarrier := by
  intro p hp
  rcases hp with ⟨hplane, h1, h2, hout⟩
  have hsum : -11 ≤ coordinateSum p := by
    dsimp [coordinateSum]
    rcases hout with h | h <;> linarith
  apply (unionGauge_eq_one_iff p).mpr
  refine ⟨(tetraGaugeU_center_ge_iff p).mpr ?_,
    (tetraGaugeV_center_ge_iff p).mpr ?_, Or.inl ?_⟩
  · exact Or.inr (Or.inl (by dsimp [spatialSlope, coordinateSum]; linarith))
  · exact Or.inr (Or.inr hout)
  · apply (tetraGaugeU_center_le_iff p).mpr
    refine ⟨hsum, ?_, ?_, ?_⟩ <;> dsimp [spatialSlope, coordinateSum] <;> linarith

theorem rawDarkRegion_subset_radial : rawDarkRegion ⊆ rawRadialCarrier := by
  intro p hp
  rcases hp with ⟨hplane, h1, h2, hsum, hout⟩
  apply (unionGauge_eq_one_iff p).mpr
  refine ⟨(tetraGaugeU_center_ge_iff p).mpr ?_,
    (tetraGaugeV_center_ge_iff p).mpr ?_, Or.inr ?_⟩
  · rcases hout with h | h
    · exact Or.inr (Or.inr (Or.inl (by dsimp [spatialSlope, coordinateSum]; linarith)))
    · exact Or.inr (Or.inr (Or.inr (by dsimp [spatialSlope, coordinateSum]; linarith)))
  · exact Or.inr (Or.inl (by linarith))
  · apply (tetraGaugeV_center_le_iff p).mpr
    exact ⟨by dsimp [coordinateSum]; linarith, by linarith, h1, h2⟩

theorem rawBaseRegion_subset_radial : rawBaseRegion ⊆ rawRadialCarrier := by
  intro p hp
  rcases hp with ⟨hsum, h0, h1, h2⟩
  apply (unionGauge_eq_one_iff p).mpr
  exact ⟨(tetraGaugeU_center_ge_iff p).mpr (Or.inl hsum.le),
    (tetraGaugeV_center_ge_iff p).mpr (Or.inl hsum.le),
    Or.inr ((tetraGaugeV_center_le_iff p).mpr ⟨hsum.ge, h0, h1, h2⟩)⟩

theorem cycle_rawLight_subset_radial (i : Fin 3) :
    cycleSpace i '' rawLightRegion ⊆ rawRadialCarrier := by
  rintro _ ⟨p, hp, rfl⟩
  change unionGauge (cycleSpace i p - rawCenter) = 1
  rw [unionGauge_cycle_center]
  exact rawLightRegion_subset_radial hp

theorem cycle_rawDark_subset_radial (i : Fin 3) :
    cycleSpace i '' rawDarkRegion ⊆ rawRadialCarrier := by
  rintro _ ⟨p, hp, rfl⟩
  change unionGauge (cycleSpace i p - rawCenter) = 1
  rw [unionGauge_cycle_center]
  exact rawDarkRegion_subset_radial hp

theorem rawRegion_subset_radial (f : Fin 7) : rawRegion f ⊆ rawRadialCarrier := by
  fin_cases f
  · exact cycle_rawLight_subset_radial 0
  · exact cycle_rawLight_subset_radial 1
  · exact cycle_rawLight_subset_radial 2
  · exact cycle_rawDark_subset_radial 0
  · exact cycle_rawDark_subset_radial 1
  · exact cycle_rawDark_subset_radial 2
  · exact rawBaseRegion_subset_radial

theorem lightSlice_of_boundary (x y z : ℝ)
    (hplane : 5 * x - 3 * y - 3 * z = -10)
    (h1 : -10 ≤ 5 * y - 3 * x - 3 * z)
    (h2 : -10 ≤ 5 * z - 3 * x - 3 * y)
    (hout : 0 ≤ x ∨ 0 ≤ y ∨ 0 ≤ z) : LightSlice x y z := by
  refine ⟨hplane, by linarith, by linarith, ?_⟩
  rcases hout with hx | hy | hz
  · by_cases hy : 0 ≤ y
    · exact Or.inl hy
    · exact Or.inr (by linarith)
  · exact Or.inl hy
  · exact Or.inr hz

theorem darkSlice_of_boundary (x y z : ℝ) (hx : x = 0)
    (hy : y ≤ 0) (hz : z ≤ 0) (hsum : -11 ≤ x + y + z)
    (hout : 5 * x - 3 * y - 3 * z ≤ -10 ∨
      5 * y - 3 * x - 3 * z ≤ -10 ∨ 5 * z - 3 * x - 3 * y ≤ -10) :
    x = 0 ∧ DarkSlice y z := by
  refine ⟨hx, hy, hz, by linarith, ?_⟩
  rcases hout with h | h | h
  · exfalso
    linarith
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- The seven explicitly charted original faces fill exactly the radial
level of the union of the two tetrahedra. No additional boundary points
or hidden faces are discarded. -/
theorem rawRegion_iUnion : (⋃ f : Fin 7, rawRegion f) = rawRadialCarrier := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset rawRegion_subset_radial
  · intro p hp
    obtain ⟨hUhi, hVhi, hlow⟩ := (unionGauge_eq_one_iff p).mp hp
    rw [tetraGaugeU_center_ge_iff] at hUhi
    rw [tetraGaugeV_center_ge_iff] at hVhi
    dsimp [coordinateSum, spatialSlope] at hUhi hVhi
    rcases hlow with hUlow | hVlow
    · obtain ⟨hs, h0, h1, h2⟩ := (tetraGaugeU_center_le_iff p).mp hUlow
      dsimp [coordinateSum, spatialSlope] at hs h0 h1 h2
      by_cases hbase : p 0 + p 1 + p 2 ≤ -11
      · apply Set.mem_iUnion_of_mem (6 : Fin 7)
        change p ∈ rawBaseRegion
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      have hout : 0 ≤ p 0 ∨ 0 ≤ p 1 ∨ 0 ≤ p 2 := hVhi.resolve_left hbase
      rcases hUhi with hbad | h0' | h1' | h2'
      · exact False.elim (hbase hbad)
      · apply Set.mem_iUnion_of_mem (0 : Fin 7)
        apply (mem_rawRegion_zero p).mpr
        exact lightSlice_of_boundary _ _ _ (by linarith) (by linarith) (by linarith) hout
      · apply Set.mem_iUnion_of_mem (1 : Fin 7)
        apply (mem_rawRegion_one p).mpr
        exact lightSlice_of_boundary _ _ _ (by linarith) (by linarith) (by linarith)
          (by simpa only [or_assoc, or_comm, or_left_comm] using hout)
      · apply Set.mem_iUnion_of_mem (2 : Fin 7)
        apply (mem_rawRegion_two p).mpr
        exact lightSlice_of_boundary _ _ _ (by linarith) (by linarith) (by linarith)
          (by simpa only [or_assoc, or_comm, or_left_comm] using hout)
    · obtain ⟨hs, h0, h1, h2⟩ := (tetraGaugeV_center_le_iff p).mp hVlow
      dsimp [coordinateSum] at hs
      by_cases hbase : p 0 + p 1 + p 2 ≤ -11
      · apply Set.mem_iUnion_of_mem (6 : Fin 7)
        change p ∈ rawBaseRegion
        exact ⟨by linarith, h0, h1, h2⟩
      have hout := hUhi.resolve_left hbase
      have hcoord := hVhi.resolve_left hbase
      rcases hcoord with h0' | h1' | h2'
      · apply Set.mem_iUnion_of_mem (3 : Fin 7)
        apply (mem_rawRegion_three p).mpr
        apply darkSlice_of_boundary _ _ _ (by linarith) h1 h2 hs
        rcases hout with h | h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inr (Or.inr (by linarith))
      · apply Set.mem_iUnion_of_mem (4 : Fin 7)
        apply (mem_rawRegion_four p).mpr
        apply darkSlice_of_boundary _ _ _ (by linarith) h2 h0 (by linarith)
        rcases hout with h | h | h
        · exact Or.inr (Or.inr (by linarith))
        · exact Or.inl (by linarith)
        · exact Or.inr (Or.inl (by linarith))
      · apply Set.mem_iUnion_of_mem (5 : Fin 7)
        apply (mem_rawRegion_five p).mpr
        apply darkSlice_of_boundary _ _ _ (by linarith) h0 h1 (by linarith)
        rcases hout with h | h | h
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inr (Or.inr (by linarith))
        · exact Or.inl (by linarith)

theorem surfaceChart_iUnion :
    (⋃ f : Fin 7, surfaceChart f '' planarRegion f) = spatialScale '' rawRadialCarrier := by
  simp_rw [surfaceChart_image]
  rw [← Set.image_iUnion, rawRegion_iUnion]

/-- The actual union of all seven spatial face images is homeomorphic to
the ordinary Euclidean sphere. -/
def surfaceChart_sphere :
    ↥(⋃ f : Fin 7, surfaceChart f '' planarRegion f) ≃ₜ ↥standardSphere := by
  let scaleHome : Space ≃ₜ Space := spatialScale.toContinuousAffineEquiv.toHomeomorph
  exact (Homeomorph.setCongr surfaceChart_iUnion).trans
    ((scaleHome.image rawRadialCarrier).symm.trans rawRadialCarrier_sphere)

end Ununfoldability.Vertex.SevenFace

end
