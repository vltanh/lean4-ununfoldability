module

public import Ununfoldability.Edge.ConvexFaced.SevenVertexTrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic

@[expose] public section

noncomputable section

/-!
# Exact corner angles of the seven-vertex example

Every angle in this module is computed from the two actual incident vectors
in an original face cycle, using the displayed integer spatial coordinates.
There are no assumed angle bounds and no external certificate input.

The finite Gram computations and elementary cosine comparisons prove that
each of the seven sectors used by `SevenVertexTrees` has total angle strictly
greater than `2 * Real.pi`. The final theorem combines this with the dual
coloring argument: every connected retained original dual graph contains
one of these consecutive sectors with the computed angular excess.

Constructing the actual embedded `PolyhedralSurface`, transporting these
angles through arbitrary rigid face placements, and proving the general
implication from a consecutive sector exceeding a full turn to planar
interior overlap remain separate obligations. This module does not assert
an `EdgeLayout` or a geometric ununfoldability theorem.

Uncompiled Lean source: no Lean, Lake, build, elaboration, or kernel check
was run.
-/

namespace Ununfoldability.Edge.ConvexFacedSevenVertex

abbrev Space := Fin 3 → ℝ

/-- The seven exact spatial points, in the original vertex labeling. -/
def position : Vertex → Space := ![
  ![9, 4, -1], ![-7, 4, -1], ![-1, -8, 1], ![5, 16, 1],
  ![0, 0, 0], ![1, 0, 0], ![1, 4, 0]]

def dot3 (p q : Space) : ℝ := p 0 * q 0 + p 1 * q 1 + p 2 * q 2

def predecessor (f : Face) (v : Vertex) : Vertex :=
  let c := faceCycle f
  c.getD ((c.idxOf v + c.length - 1) % c.length) 0

def successor (f : Face) (v : Vertex) : Vertex :=
  let c := faceCycle f
  c.getD ((c.idxOf v + 1) % c.length) 0

/-- Dot product of the two original incident edge vectors at this corner. -/
def cornerDot (f : Face) (v : Vertex) : ℝ :=
  dot3 (position (predecessor f v) - position v)
    (position (successor f v) - position v)

/-- Product of the squared lengths of those same original edge vectors. -/
def cornerNormProduct (f : Face) (v : Vertex) : ℝ :=
  dot3 (position (predecessor f v) - position v)
      (position (predecessor f v) - position v) *
    dot3 (position (successor f v) - position v)
      (position (successor f v) - position v)

def normalizedAngle (d n : ℝ) : ℝ := Real.arccos (d / Real.sqrt n)

/-- The actual unsigned Euclidean corner angle from its incident vectors. -/
def cornerAngle (f : Face) (v : Vertex) : ℝ :=
  normalizedAngle (cornerDot f v) (cornerNormProduct f v)

private theorem normalizedCosine_mem {d n : ℝ} (hn : 0 < n) (hd : d ^ 2 < n) :
    -1 < d / Real.sqrt n ∧ d / Real.sqrt n < 1 := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hb := Real.sq_lt.mp hd
  constructor
  · apply (lt_div_iff₀ hs).mpr
    simpa only [neg_one_mul] using hb.1
  · apply (div_lt_iff₀ hs).mpr
    simpa only [one_mul] using hb.2

private theorem normalizedAngle_gt_of_cosine {d n a : ℝ}
    (hn : 0 < n) (hd : d ^ 2 < n) (ha0 : 0 ≤ a) (haπ : a ≤ Real.pi)
    (hcos : d < Real.sqrt n * Real.cos a) :
    a < normalizedAngle d n := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hq := normalizedCosine_mem hn hd
  have hquot : d / Real.sqrt n < Real.cos a := by
    apply (div_lt_iff₀ hs).mpr
    simpa only [mul_comm] using hcos
  have h := Real.arccos_lt_arccos hq.1.le hquot (Real.cos_le_one a)
  rw [Real.arccos_cos ha0 haπ] at h
  exact h

private theorem normalizedAngle_gt_of_nonneg_cosine {d n a : ℝ}
    (hn : 0 < n) (hd : d ^ 2 < n) (ha0 : 0 ≤ a) (haπ : a ≤ Real.pi)
    (hc : 0 ≤ Real.cos a) (hd0 : 0 ≤ d)
    (hcmp : d ^ 2 < n * Real.cos a ^ 2) :
    a < normalizedAngle d n := by
  apply normalizedAngle_gt_of_cosine hn hd ha0 haπ
  have hp : 0 ≤ Real.sqrt n * Real.cos a :=
    mul_nonneg (Real.sqrt_nonneg n) hc
  apply (sq_lt_sq₀ hd0 hp).mp
  simpa only [mul_pow, Real.sq_sqrt hn.le] using hcmp

private theorem normalizedAngle_gt_of_nonpos_cosine {d n a : ℝ}
    (hn : 0 < n) (hd : d ^ 2 < n) (ha0 : 0 ≤ a) (haπ : a ≤ Real.pi)
    (hc : Real.cos a ≤ 0) (hd0 : d < 0)
    (hcmp : n * Real.cos a ^ 2 < d ^ 2) :
    a < normalizedAngle d n := by
  apply normalizedAngle_gt_of_cosine hn hd ha0 haπ
  have hp : Real.sqrt n * Real.cos a ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg n) hc
  have hneg : -(Real.sqrt n * Real.cos a) < -d := by
    apply (sq_lt_sq₀ (neg_nonneg.mpr hp) (neg_nonneg.mpr hd0.le)).mp
    simpa only [neg_sq, mul_pow, Real.sq_sqrt hn.le] using hcmp
  exact neg_lt_neg_iff.mp hneg

private theorem sqrt_three_lt_seven_fourths : Real.sqrt 3 < (7 : ℝ) / 4 := by
  exact (Real.sqrt_lt (by norm_num : (0 : ℝ) ≤ 3)
    (by norm_num : (0 : ℝ) ≤ 7 / 4)).mpr (by norm_num)

private theorem cos_three_pi_div_four_sq :
    Real.cos (3 * Real.pi / 4) ^ 2 = (1 : ℝ) / 2 := by
  rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
    Real.cos_pi_sub, neg_sq, Real.cos_pi_div_four, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem cos_five_pi_div_six_sq :
    Real.cos (5 * Real.pi / 6) ^ 2 = (3 : ℝ) / 4 := by
  rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring,
    Real.cos_pi_sub, neg_sq, Real.sq_cos_pi_div_six]

private theorem cos_five_pi_div_twelve_sq :
    Real.cos (5 * Real.pi / 12) ^ 2 = (2 - Real.sqrt 3) / 4 := by
  have h := Real.cos_two_mul (5 * Real.pi / 12)
  rw [show 2 * (5 * Real.pi / 12) = Real.pi - Real.pi / 6 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_six] at h
  linarith

private theorem cos_eleven_pi_div_twelve_sq :
    Real.cos (11 * Real.pi / 12) ^ 2 = (2 + Real.sqrt 3) / 4 := by
  have h := Real.cos_two_mul (11 * Real.pi / 12)
  rw [show 2 * (11 * Real.pi / 12) = 2 * Real.pi - Real.pi / 6 by ring,
    Real.cos_two_pi_sub, Real.cos_pi_div_six] at h
  linarith

private theorem cos_five_pi_div_twelve_sq_lower :
    (1 : ℝ) / 16 < Real.cos (5 * Real.pi / 12) ^ 2 := by
  rw [cos_five_pi_div_twelve_sq]
  linarith [sqrt_three_lt_seven_fourths]

private theorem cos_eleven_pi_div_twelve_sq_upper :
    Real.cos (11 * Real.pi / 12) ^ 2 < (15 : ℝ) / 16 := by
  rw [cos_eleven_pi_div_twelve_sq]
  linarith [sqrt_three_lt_seven_fourths]

private theorem normalizedAngle_gt_zero {d n : ℝ}
    (hn : 0 < n) (hd : d ^ 2 < n) : 0 < normalizedAngle d n := by
  exact Real.arccos_pos.mpr (normalizedCosine_mem hn hd).2

private theorem normalizedAngle_gt_pi_div_three {d n : ℝ}
    (hn : 0 < n) (hd : d ^ 2 < n) (hd0 : 0 ≤ d) (hcmp : 4 * d ^ 2 < n) :
    Real.pi / 3 < normalizedAngle d n := by
  apply normalizedAngle_gt_of_nonneg_cosine hn hd
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (by rw [Real.cos_pi_div_three]; norm_num) hd0
  rw [Real.cos_pi_div_three]
  nlinarith

private theorem normalizedAngle_gt_five_pi_div_twelve {d n : ℝ}
    (hn : 0 < n) (hd : d ^ 2 < n) (hd0 : 0 ≤ d) (hcmp : 16 * d ^ 2 < n) :
    5 * Real.pi / 12 < normalizedAngle d n := by
  apply normalizedAngle_gt_of_nonneg_cosine hn hd
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩) hd0
  have hm := mul_lt_mul_of_pos_left cos_five_pi_div_twelve_sq_lower hn
  nlinarith

private theorem normalizedAngle_gt_pi_div_two {d n : ℝ}
    (hn : 0 < n) (hd0 : d < 0) : Real.pi / 2 < normalizedAngle d n := by
  exact Real.pi_div_two_lt_arccos.mpr
    (div_neg_of_neg_of_pos hd0 (Real.sqrt_pos.mpr hn))

private theorem normalizedAngle_gt_three_pi_div_four {d n : ℝ}
    (hn : 0 < n) (hd : d ^ 2 < n) (hd0 : d < 0) (hcmp : n < 2 * d ^ 2) :
    3 * Real.pi / 4 < normalizedAngle d n := by
  apply normalizedAngle_gt_of_nonpos_cosine hn hd
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (Real.cos_nonpos_of_pi_div_two_le_of_le
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])) hd0
  rw [cos_three_pi_div_four_sq]
  nlinarith

private theorem normalizedAngle_gt_five_pi_div_six {d n : ℝ}
    (hn : 0 < n) (hd : d ^ 2 < n) (hd0 : d < 0) (hcmp : 3 * n < 4 * d ^ 2) :
    5 * Real.pi / 6 < normalizedAngle d n := by
  apply normalizedAngle_gt_of_nonpos_cosine hn hd
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (Real.cos_nonpos_of_pi_div_two_le_of_le
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])) hd0
  rw [cos_five_pi_div_six_sq]
  nlinarith

private theorem normalizedAngle_gt_eleven_pi_div_twelve {d n : ℝ}
    (hn : 0 < n) (hd : d ^ 2 < n) (hd0 : d < 0) (hcmp : 15 * n < 16 * d ^ 2) :
    11 * Real.pi / 12 < normalizedAngle d n := by
  apply normalizedAngle_gt_of_nonpos_cosine hn hd
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (Real.cos_nonpos_of_pi_div_two_le_of_le
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])) hd0
  have hm := mul_lt_mul_of_pos_left cos_eleven_pi_div_twelve_sq_upper hn
  nlinarith

/-- The fourteen actual corners used by the local obstruction. -/
def selectedCorner : Fin 14 → Face × Vertex := ![
  (0, 4), (0, 5), (1, 4), (1, 6), (2, 5), (3, 4), (3, 5),
  (4, 5), (4, 6), (5, 5), (5, 6), (6, 6), (7, 4), (7, 6)]

def selectedPredecessor : Fin 14 → Vertex := ![1, 4, 6, 3, 3, 2, 4, 3, 5, 0, 5, 1, 1, 4]

def selectedSuccessor : Fin 14 → Vertex := ![5, 0, 2, 4, 2, 5, 2, 6, 3, 6, 0, 0, 6, 1]

/-- A finite structural check: the lookup really takes the neighboring
vertices in each original polygon, including its closing edge. -/
theorem selected_corner_incidence (i : Fin 14) :
    (selectedCorner i).2 ∈ faceCycle (selectedCorner i).1 ∧
      predecessor (selectedCorner i).1 (selectedCorner i).2 = selectedPredecessor i ∧
      successor (selectedCorner i).1 (selectedCorner i).2 = selectedSuccessor i := by
  fin_cases i <;> decide

def selectedDot : Fin 14 → ℝ := ![-7, -8, -33, -52, -135, -1, 2, 64, -48, 16, 0, -63, 9, 8]

def selectedNormProduct : Fin 14 → ℝ := ![
  66, 81, 1122, 2737, 18837, 66, 69, 4368, 2576, 1296, 1040, 4225, 1122, 1105]

/-- Every Gram value is derived from the exact displayed spatial points. -/
theorem selected_corner_gram (i : Fin 14) :
    cornerDot (selectedCorner i).1 (selectedCorner i).2 = selectedDot i ∧
      cornerNormProduct (selectedCorner i).1 (selectedCorner i).2 = selectedNormProduct i := by
  simp only [cornerDot, cornerNormProduct,
    (selected_corner_incidence i).2.1, (selected_corner_incidence i).2.2]
  fin_cases i <;>
    norm_num [selectedCorner, selectedPredecessor, selectedSuccessor,
      selectedDot, selectedNormProduct, dot3, position]

theorem selected_gram_nondegenerate (i : Fin 14) :
    0 < selectedNormProduct i ∧ selectedDot i ^ 2 < selectedNormProduct i := by
  fin_cases i <;> norm_num [selectedDot, selectedNormProduct]

theorem selected_angle_eq (i : Fin 14) :
    cornerAngle (selectedCorner i).1 (selectedCorner i).2 =
      normalizedAngle (selectedDot i) (selectedNormProduct i) := by
  simp only [cornerAngle, (selected_corner_gram i).1, (selected_corner_gram i).2]

/-- All selected corners are nondegenerate Euclidean angles, strictly
between zero and pi, not junk values of `Real.arccos`. -/
theorem selected_angle_mem (i : Fin 14) :
    0 < cornerAngle (selectedCorner i).1 (selectedCorner i).2 ∧
      cornerAngle (selectedCorner i).1 (selectedCorner i).2 < Real.pi := by
  simp only [selected_angle_eq, normalizedAngle]
  have hn := selected_gram_nondegenerate i
  have hb := normalizedCosine_mem hn.1 hn.2
  exact ⟨Real.arccos_pos.mpr hb.2, Real.arccos_lt_pi.mpr hb.1⟩

theorem corner_0_4_lower :
    3 * Real.pi / 4 < cornerAngle 0 4 := by
  have h : cornerAngle 0 4 = normalizedAngle (-7) 66 := by
    simpa [selectedCorner, selectedDot, selectedNormProduct] using
      selected_angle_eq (0 : Fin 14)
  rw [h]
  apply normalizedAngle_gt_three_pi_div_four <;> norm_num

theorem corner_0_5_lower :
    5 * Real.pi / 6 < cornerAngle 0 5 := by
  have h : cornerAngle 0 5 = normalizedAngle (-8) 81 := by
    simpa [selectedCorner, selectedDot, selectedNormProduct] using
      selected_angle_eq (1 : Fin 14)
  rw [h]
  apply normalizedAngle_gt_five_pi_div_six <;> norm_num

theorem corner_1_4_lower :
    11 * Real.pi / 12 < cornerAngle 1 4 := by
  have h : cornerAngle 1 4 = normalizedAngle (-33) 1122 := by
    simpa [selectedCorner, selectedDot, selectedNormProduct] using
      selected_angle_eq (2 : Fin 14)
  rw [h]
  apply normalizedAngle_gt_eleven_pi_div_twelve <;> norm_num

theorem corner_1_6_lower :
    11 * Real.pi / 12 < cornerAngle 1 6 := by
  have h : cornerAngle 1 6 = normalizedAngle (-52) 2737 := by
    simpa [selectedCorner, selectedDot, selectedNormProduct] using
      selected_angle_eq (3 : Fin 14)
  rw [h]
  apply normalizedAngle_gt_eleven_pi_div_twelve <;> norm_num

theorem corner_2_5_lower :
    11 * Real.pi / 12 < cornerAngle 2 5 := by
  have h : cornerAngle 2 5 = normalizedAngle (-135) 18837 := by
    simpa [selectedCorner, selectedDot, selectedNormProduct] using
      selected_angle_eq (4 : Fin 14)
  rw [h]
  apply normalizedAngle_gt_eleven_pi_div_twelve <;> norm_num

theorem corner_3_4_lower :
    Real.pi / 2 < cornerAngle 3 4 := by
  have h : cornerAngle 3 4 = normalizedAngle (-1) 66 := by
    simpa [selectedCorner, selectedDot, selectedNormProduct] using
      selected_angle_eq (5 : Fin 14)
  rw [h]
  apply normalizedAngle_gt_pi_div_two <;> norm_num

theorem corner_3_5_lower :
    5 * Real.pi / 12 < cornerAngle 3 5 := by
  have h : cornerAngle 3 5 = normalizedAngle (2) 69 := by
    simpa [selectedCorner, selectedDot, selectedNormProduct] using
      selected_angle_eq (6 : Fin 14)
  rw [h]
  apply normalizedAngle_gt_five_pi_div_twelve <;> norm_num

theorem corner_4_5_lower :
    0 < cornerAngle 4 5 := by
  have h : cornerAngle 4 5 = normalizedAngle (64) 4368 := by
    simpa [selectedCorner, selectedDot, selectedNormProduct] using
      selected_angle_eq (7 : Fin 14)
  rw [h]
  apply normalizedAngle_gt_zero <;> norm_num

theorem corner_4_6_lower :
    5 * Real.pi / 6 < cornerAngle 4 6 := by
  have h : cornerAngle 4 6 = normalizedAngle (-48) 2576 := by
    simpa [selectedCorner, selectedDot, selectedNormProduct] using
      selected_angle_eq (8 : Fin 14)
  rw [h]
  apply normalizedAngle_gt_five_pi_div_six <;> norm_num

theorem corner_5_5_lower :
    Real.pi / 3 < cornerAngle 5 5 := by
  have h : cornerAngle 5 5 = normalizedAngle (16) 1296 := by
    simpa [selectedCorner, selectedDot, selectedNormProduct] using
      selected_angle_eq (9 : Fin 14)
  rw [h]
  apply normalizedAngle_gt_pi_div_three <;> norm_num

theorem corner_5_6_eq :
    cornerAngle 5 6 = Real.pi / 2 := by
  have h : cornerAngle 5 6 = normalizedAngle (0) 1040 := by
    simpa [selectedCorner, selectedDot, selectedNormProduct] using
      selected_angle_eq (10 : Fin 14)
  rw [h]
  simp [normalizedAngle]

theorem corner_6_6_lower :
    11 * Real.pi / 12 < cornerAngle 6 6 := by
  have h : cornerAngle 6 6 = normalizedAngle (-63) 4225 := by
    simpa [selectedCorner, selectedDot, selectedNormProduct] using
      selected_angle_eq (11 : Fin 14)
  rw [h]
  apply normalizedAngle_gt_eleven_pi_div_twelve <;> norm_num

theorem corner_7_4_lower :
    Real.pi / 3 < cornerAngle 7 4 := by
  have h : cornerAngle 7 4 = normalizedAngle (9) 1122 := by
    simpa [selectedCorner, selectedDot, selectedNormProduct] using
      selected_angle_eq (12 : Fin 14)
  rw [h]
  apply normalizedAngle_gt_pi_div_three <;> norm_num

theorem corner_7_6_lower :
    5 * Real.pi / 12 < cornerAngle 7 6 := by
  have h : cornerAngle 7 6 = normalizedAngle (8) 1105 := by
    simpa [selectedCorner, selectedDot, selectedNormProduct] using
      selected_angle_eq (13 : Fin 14)
  rw [h]
  apply normalizedAngle_gt_five_pi_div_twelve <;> norm_num

/-- The two middle corners of the four-face sector are both acute. -/
theorem corner_4_5_upper : cornerAngle 4 5 < Real.pi / 2 := by
  have h : cornerAngle 4 5 = normalizedAngle 64 4368 := by
    simpa [selectedCorner, selectedDot, selectedNormProduct] using
      selected_angle_eq (7 : Fin 14)
  rw [h]
  exact Real.arccos_lt_pi_div_two.mpr
    (div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))

theorem corner_5_5_upper : cornerAngle 5 5 < Real.pi / 2 := by
  have h : cornerAngle 5 5 = normalizedAngle 16 1296 := by
    simpa [selectedCorner, selectedDot, selectedNormProduct] using
      selected_angle_eq (9 : Fin 14)
  rw [h]
  exact Real.arccos_lt_pi_div_two.mpr
    (div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))

/-- In the exceptional four-face path, the first three corners have not
yet completed a full turn. Thus a coherent fan's last corner wraps across
its first ray. -/
theorem four_face_sector_prefix_lt_full_turn :
    cornerAngle 0 5 + cornerAngle 5 5 + cornerAngle 4 5 < 2 * Real.pi := by
  have hfirst : cornerAngle 0 5 < Real.pi := by
    simpa [selectedCorner] using (selected_angle_mem (1 : Fin 14)).2
  linarith [corner_5_5_upper, corner_4_5_upper]

theorem four_face_sector_suffix_lt_full_turn :
    cornerAngle 5 5 + cornerAngle 4 5 + cornerAngle 2 5 < 2 * Real.pi := by
  have hlast : cornerAngle 2 5 < Real.pi := by
    simpa [selectedCorner] using (selected_angle_mem (4 : Fin 14)).2
  linarith [corner_5_5_upper, corner_4_5_upper]

/-- The seven consecutive original-face paths, in BadSector order. -/
def sectorFaces : Fin 7 → List Face := ![
  [0, 7, 1], [0, 3, 1], [0, 3, 2], [0, 5, 4, 2],
  [1, 7, 6], [1, 4, 5], [4, 5, 6]]

def sectorVertex : Fin 7 → Vertex := ![4, 4, 5, 5, 6, 6, 6]

def sectorAngle (i : Fin 7) : ℝ :=
  ((sectorFaces i).map fun f => cornerAngle f (sectorVertex i)).sum

theorem sector_0_excess :
    2 * Real.pi < cornerAngle 0 4 + cornerAngle 7 4 + cornerAngle 1 4 := by
  linarith [corner_0_4_lower, corner_7_4_lower, corner_1_4_lower, Real.pi_pos]

theorem sector_1_excess :
    2 * Real.pi < cornerAngle 0 4 + cornerAngle 3 4 + cornerAngle 1 4 := by
  linarith [corner_0_4_lower, corner_3_4_lower, corner_1_4_lower, Real.pi_pos]

theorem sector_2_excess :
    2 * Real.pi < cornerAngle 0 5 + cornerAngle 3 5 + cornerAngle 2 5 := by
  linarith [corner_0_5_lower, corner_3_5_lower, corner_2_5_lower, Real.pi_pos]

theorem sector_3_excess :
    2 * Real.pi <
      cornerAngle 0 5 + cornerAngle 5 5 + cornerAngle 4 5 + cornerAngle 2 5 := by
  linarith [corner_0_5_lower, corner_5_5_lower, corner_4_5_lower,
    corner_2_5_lower, Real.pi_pos]

theorem sector_4_excess :
    2 * Real.pi < cornerAngle 1 6 + cornerAngle 7 6 + cornerAngle 6 6 := by
  linarith [corner_1_6_lower, corner_7_6_lower, corner_6_6_lower, Real.pi_pos]

theorem sector_5_excess :
    2 * Real.pi < cornerAngle 1 6 + cornerAngle 4 6 + cornerAngle 5 6 := by
  linarith [corner_1_6_lower, corner_4_6_lower, corner_5_6_eq, Real.pi_pos]

theorem sector_6_excess :
    2 * Real.pi < cornerAngle 4 6 + cornerAngle 5 6 + cornerAngle 6 6 := by
  linarith [corner_4_6_lower, corner_5_6_eq, corner_6_6_lower, Real.pi_pos]

/-- Every sector used by the combinatorial obstruction exceeds a full turn,
with its angles derived from the concrete integer coordinates. -/
theorem sectorAngle_gt_full_turn (i : Fin 7) : 2 * Real.pi < sectorAngle i := by
  fin_cases i
  · simpa [sectorAngle, sectorFaces, sectorVertex, add_assoc] using sector_0_excess
  · simpa [sectorAngle, sectorFaces, sectorVertex, add_assoc] using sector_1_excess
  · simpa [sectorAngle, sectorFaces, sectorVertex, add_assoc] using sector_2_excess
  · simpa [sectorAngle, sectorFaces, sectorVertex, add_assoc] using sector_3_excess
  · simpa [sectorAngle, sectorFaces, sectorVertex, add_assoc] using sector_4_excess
  · simpa [sectorAngle, sectorFaces, sectorVertex, add_assoc] using sector_5_excess
  · simpa [sectorAngle, sectorFaces, sectorVertex, add_assoc] using sector_6_excess

/-- The consecutive face pairs within one of the displayed sectors. -/
def sectorHinges (i : Fin 7) : List (Face × Face) :=
  (sectorFaces i).zip ((sectorFaces i).drop 1)

/-- The listed paths consist of distinct faces at the stated common vertex,
and every consecutive pair shares an actual original edge through it. -/
theorem sector_incidence (i : Fin 7) :
    (sectorFaces i).Nodup ∧
      (∀ f ∈ sectorFaces i, sectorVertex i ∈ faceCycle f) ∧
      (∀ e ∈ sectorHinges i, ∃ w : Vertex,
        w ≠ sectorVertex i ∧
          hasBoundaryEdge e.1 (sectorVertex i) w ∧
          hasBoundaryEdge e.2 (sectorVertex i) w) := by
  fin_cases i <;> decide

/-- In a middle face the entering and departing hinges are its two
different original boundary sides at the common corner. Thus these are
consecutive corner sectors, not merely arbitrary paths in the dual graph. -/
theorem sector_middle_incidence (i : Fin 7) :
    ∀ j : Fin 2, j.val + 2 < (sectorFaces i).length →
      let f := (sectorFaces i).getD j.val 0
      let g := (sectorFaces i).getD (j.val + 1) 0
      let h := (sectorFaces i).getD (j.val + 2) 0
      let v := sectorVertex i
      ∃ u w : Vertex, u ≠ w ∧ u ≠ v ∧ w ≠ v ∧
        hasBoundaryEdge f v u ∧ hasBoundaryEdge g v u ∧
        hasBoundaryEdge g v w ∧ hasBoundaryEdge h v w ∧
        ((predecessor g v = u ∧ successor g v = w) ∨
          (predecessor g v = w ∧ successor g v = u)) := by
  fin_cases i <;> decide

/-- All original hinges joining the faces of this sector are retained. -/
def RetainsSector (G : SimpleGraph Face) (i : Fin 7) : Prop :=
  ∀ e ∈ sectorHinges i, G.Adj e.1 e.2

theorem badSector_has_retained_sector (G : SimpleGraph Face) (h : BadSector G) :
    ∃ i : Fin 7, RetainsSector G i := by
  rcases h with h | h | h | h | h | h | h
  · refine ⟨0, ?_⟩
    simpa [RetainsSector, sectorHinges, sectorFaces] using
      (show G.Adj 0 7 ∧ G.Adj 7 1 from ⟨h.1, G.symm h.2⟩)
  · refine ⟨1, ?_⟩
    simpa [RetainsSector, sectorHinges, sectorFaces] using
      (show G.Adj 0 3 ∧ G.Adj 3 1 from ⟨h.1, G.symm h.2⟩)
  · refine ⟨2, ?_⟩
    simpa [RetainsSector, sectorHinges, sectorFaces] using
      (show G.Adj 0 3 ∧ G.Adj 3 2 from ⟨h.1, G.symm h.2⟩)
  · refine ⟨3, ?_⟩
    simpa [RetainsSector, sectorHinges, sectorFaces] using
      (show G.Adj 0 5 ∧ G.Adj 5 4 ∧ G.Adj 4 2 from
        ⟨h.1, G.symm h.2.2, G.symm h.2.1⟩)
  · refine ⟨4, ?_⟩
    simpa [RetainsSector, sectorHinges, sectorFaces] using
      (show G.Adj 1 7 ∧ G.Adj 7 6 from ⟨h.1, G.symm h.2⟩)
  · refine ⟨5, ?_⟩
    simpa [RetainsSector, sectorHinges, sectorFaces] using
      (show G.Adj 1 4 ∧ G.Adj 4 5 from h)
  · refine ⟨6, ?_⟩
    simpa [RetainsSector, sectorHinges, sectorFaces] using
      (show G.Adj 4 5 ∧ G.Adj 5 6 from h)

/-- A complete finite-coordinate angle component: any connected retained
original dual graph has a retained consecutive sector whose actual corner
angles sum to more than a full turn. No planar-overlap conclusion is assumed
or asserted here. -/
theorem connected_has_excess_angle_sector (G : SimpleGraph Face)
    (hsub : ∀ ⦃f g⦄, G.Adj f g → originalAdj f g)
    (hc : G.Connected) :
    ∃ i : Fin 7, RetainsSector G i ∧ 2 * Real.pi < sectorAngle i := by
  obtain ⟨i, hi⟩ := badSector_has_retained_sector G (connected_has_badSector G hsub hc)
  exact ⟨i, hi, sectorAngle_gt_full_turn i⟩

end Ununfoldability.Edge.ConvexFacedSevenVertex

end
