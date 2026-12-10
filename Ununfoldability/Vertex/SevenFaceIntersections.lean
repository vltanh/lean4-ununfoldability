module

public import Ununfoldability.Vertex.SevenFaceSpatial

@[expose] public section

noncomputable section

/-!
# Exact spatial common cells for all twenty-one face pairs

Every intersection is proved from the literal linear inequalities of the
two face images. Nonempty intersections are exactly the segment joining
their two original common labels. All remaining pairs are disjoint.
The segment parameter is displayed explicitly in each forward proof.

No nonintersection, embeddedness, or common-cell assertion is assumed.
Uncompiled draft.
-/

namespace Ununfoldability.Vertex.SevenFace

open Set Minima

theorem mem_rawRegion_six (p : Space) :
    p ∈ rawRegion 6 ↔ p 0 + p 1 + p 2 = -11 ∧ p 0 ≤ 0 ∧ p 1 ≤ 0 ∧ p 2 ≤ 0 := Iff.rfl

theorem rawRegion_inter_0_1 :
    rawRegion 0 ∩ rawRegion 1 = segment ℝ (rawPoint 0) (rawPoint 3) := by
  ext p
  constructor
  · rintro ⟨hf, hg⟩
    rw [mem_rawRegion_zero] at hf
    rw [mem_rawRegion_one] at hg
    let t : ℝ := (10 - p 0) / 15
    rcases hf with ⟨hf0, hf1, hf2, hf3 | hf3⟩ <;>
      rcases hg with ⟨hg0, hg1, hg2, hg3 | hg3⟩
    all_goals
      refine ⟨1 - t, t, ?_, ?_, by ring, ?_⟩
      · dsimp [t]
        linarith
      · dsimp [t]
        linarith
      · funext i
        fin_cases i <;> norm_num [t, rawPoint] <;> linarith
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    constructor
    · apply (mem_rawRegion_zero _).mpr
      refine ⟨?_, ?_, ?_, Or.inr ?_⟩ <;> norm_num [rawPoint] <;> linarith
    · apply (mem_rawRegion_one _).mpr
      refine ⟨?_, ?_, ?_, Or.inl ?_⟩ <;> norm_num [rawPoint] <;> linarith

theorem rawRegion_inter_0_2 :
    rawRegion 0 ∩ rawRegion 2 = segment ℝ (rawPoint 0) (rawPoint 2) := by
  ext p
  constructor
  · rintro ⟨hf, hg⟩
    rw [mem_rawRegion_zero] at hf
    rw [mem_rawRegion_two] at hg
    let t : ℝ := (10 - p 0) / 15
    rcases hf with ⟨hf0, hf1, hf2, hf3 | hf3⟩ <;>
      rcases hg with ⟨hg0, hg1, hg2, hg3 | hg3⟩
    all_goals
      refine ⟨1 - t, t, ?_, ?_, by ring, ?_⟩
      · dsimp [t]
        linarith
      · dsimp [t]
        linarith
      · funext i
        fin_cases i <;> norm_num [t, rawPoint] <;> linarith
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    constructor
    · apply (mem_rawRegion_zero _).mpr
      refine ⟨?_, ?_, ?_, Or.inl ?_⟩ <;> norm_num [rawPoint] <;> linarith
    · apply (mem_rawRegion_two _).mpr
      refine ⟨?_, ?_, ?_, Or.inr ?_⟩ <;> norm_num [rawPoint] <;> linarith

theorem rawRegion_inter_0_3 : rawRegion 0 ∩ rawRegion 3 = ∅ := by
  ext p
  constructor
  · rintro ⟨hf, hg⟩
    rw [mem_rawRegion_zero] at hf
    rw [mem_rawRegion_three] at hg
    rcases hf with ⟨hf0, hf1, hf2, hf3 | hf3⟩ <;>
      rcases hg with ⟨hg0, hg1, hg2, hg3, hg4 | hg4⟩
    all_goals linarith
  · intro h
    exact False.elim h

theorem rawRegion_inter_0_4 :
    rawRegion 0 ∩ rawRegion 4 = segment ℝ (rawPoint 2) (rawPoint 4) := by
  ext p
  constructor
  · rintro ⟨hf, hg⟩
    rw [mem_rawRegion_zero] at hf
    rw [mem_rawRegion_four] at hg
    let t : ℝ := (p 0 - (-5)) / 3
    rcases hf with ⟨hf0, hf1, hf2, hf3 | hf3⟩ <;>
      rcases hg with ⟨hg0, hg1, hg2, hg3, hg4 | hg4⟩
    all_goals
      refine ⟨1 - t, t, ?_, ?_, by ring, ?_⟩
      · dsimp [t]
        linarith
      · dsimp [t]
        linarith
      · funext i
        fin_cases i <;> norm_num [t, rawPoint] <;> linarith
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    constructor
    · apply (mem_rawRegion_zero _).mpr
      refine ⟨?_, ?_, ?_, Or.inl ?_⟩ <;> norm_num [rawPoint] <;> linarith
    · apply (mem_rawRegion_four _).mpr
      refine ⟨?_, ?_, ?_, ?_, Or.inr ?_⟩ <;> norm_num [rawPoint] <;> linarith

theorem rawRegion_inter_0_5 :
    rawRegion 0 ∩ rawRegion 5 = segment ℝ (rawPoint 4) (rawPoint 3) := by
  ext p
  constructor
  · rintro ⟨hf, hg⟩
    rw [mem_rawRegion_zero] at hf
    rw [mem_rawRegion_five] at hg
    let t : ℝ := ((-2) - p 0) / 3
    rcases hf with ⟨hf0, hf1, hf2, hf3 | hf3⟩ <;>
      rcases hg with ⟨hg0, hg1, hg2, hg3, hg4 | hg4⟩
    all_goals
      refine ⟨1 - t, t, ?_, ?_, by ring, ?_⟩
      · dsimp [t]
        linarith
      · dsimp [t]
        linarith
      · funext i
        fin_cases i <;> norm_num [t, rawPoint] <;> linarith
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    constructor
    · apply (mem_rawRegion_zero _).mpr
      refine ⟨?_, ?_, ?_, Or.inr ?_⟩ <;> norm_num [rawPoint] <;> linarith
    · apply (mem_rawRegion_five _).mpr
      refine ⟨?_, ?_, ?_, ?_, Or.inl ?_⟩ <;> norm_num [rawPoint] <;> linarith

theorem rawRegion_inter_0_6 : rawRegion 0 ∩ rawRegion 6 = ∅ := by
  ext p
  constructor
  · rintro ⟨hf, hg⟩
    rw [mem_rawRegion_zero] at hf
    rw [mem_rawRegion_six] at hg
    rcases hf with ⟨hf0, hf1, hf2, hf3 | hf3⟩ <;>
      rcases hg with ⟨hg0, hg1, hg2, hg3⟩
    all_goals linarith
  · intro h
    exact False.elim h

theorem rawRegion_inter_1_2 :
    rawRegion 1 ∩ rawRegion 2 = segment ℝ (rawPoint 0) (rawPoint 1) := by
  ext p
  constructor
  · rintro ⟨hf, hg⟩
    rw [mem_rawRegion_one] at hf
    rw [mem_rawRegion_two] at hg
    let t : ℝ := (10 - p 0) / 10
    rcases hf with ⟨hf0, hf1, hf2, hf3 | hf3⟩ <;>
      rcases hg with ⟨hg0, hg1, hg2, hg3 | hg3⟩
    all_goals
      refine ⟨1 - t, t, ?_, ?_, by ring, ?_⟩
      · dsimp [t]
        linarith
      · dsimp [t]
        linarith
      · funext i
        fin_cases i <;> norm_num [t, rawPoint] <;> linarith
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    constructor
    · apply (mem_rawRegion_one _).mpr
      refine ⟨?_, ?_, ?_, Or.inr ?_⟩ <;> norm_num [rawPoint] <;> linarith
    · apply (mem_rawRegion_two _).mpr
      refine ⟨?_, ?_, ?_, Or.inl ?_⟩ <;> norm_num [rawPoint] <;> linarith

theorem rawRegion_inter_1_3 :
    rawRegion 1 ∩ rawRegion 3 = segment ℝ (rawPoint 5) (rawPoint 1) := by
  ext p
  constructor
  · rintro ⟨hf, hg⟩
    rw [mem_rawRegion_one] at hf
    rw [mem_rawRegion_three] at hg
    let t : ℝ := ((-2) - p 1) / 3
    rcases hf with ⟨hf0, hf1, hf2, hf3 | hf3⟩ <;>
      rcases hg with ⟨hg0, hg1, hg2, hg3, hg4 | hg4⟩
    all_goals
      refine ⟨1 - t, t, ?_, ?_, by ring, ?_⟩
      · dsimp [t]
        linarith
      · dsimp [t]
        linarith
      · funext i
        fin_cases i <;> norm_num [t, rawPoint] <;> linarith
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    constructor
    · apply (mem_rawRegion_one _).mpr
      refine ⟨?_, ?_, ?_, Or.inr ?_⟩ <;> norm_num [rawPoint] <;> linarith
    · apply (mem_rawRegion_three _).mpr
      refine ⟨?_, ?_, ?_, ?_, Or.inl ?_⟩ <;> norm_num [rawPoint] <;> linarith

theorem rawRegion_inter_1_4 : rawRegion 1 ∩ rawRegion 4 = ∅ := by
  ext p
  constructor
  · rintro ⟨hf, hg⟩
    rw [mem_rawRegion_one] at hf
    rw [mem_rawRegion_four] at hg
    rcases hf with ⟨hf0, hf1, hf2, hf3 | hf3⟩ <;>
      rcases hg with ⟨hg0, hg1, hg2, hg3, hg4 | hg4⟩
    all_goals linarith
  · intro h
    exact False.elim h

theorem rawRegion_inter_1_5 :
    rawRegion 1 ∩ rawRegion 5 = segment ℝ (rawPoint 3) (rawPoint 5) := by
  ext p
  constructor
  · rintro ⟨hf, hg⟩
    rw [mem_rawRegion_one] at hf
    rw [mem_rawRegion_five] at hg
    let t : ℝ := (p 0 - (-5)) / 5
    rcases hf with ⟨hf0, hf1, hf2, hf3 | hf3⟩ <;>
      rcases hg with ⟨hg0, hg1, hg2, hg3, hg4 | hg4⟩
    all_goals
      refine ⟨1 - t, t, ?_, ?_, by ring, ?_⟩
      · dsimp [t]
        linarith
      · dsimp [t]
        linarith
      · funext i
        fin_cases i <;> norm_num [t, rawPoint] <;> linarith
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    constructor
    · apply (mem_rawRegion_one _).mpr
      refine ⟨?_, ?_, ?_, Or.inl ?_⟩ <;> norm_num [rawPoint] <;> linarith
    · apply (mem_rawRegion_five _).mpr
      refine ⟨?_, ?_, ?_, ?_, Or.inr ?_⟩ <;> norm_num [rawPoint] <;> linarith

theorem rawRegion_inter_1_6 : rawRegion 1 ∩ rawRegion 6 = ∅ := by
  ext p
  constructor
  · rintro ⟨hf, hg⟩
    rw [mem_rawRegion_one] at hf
    rw [mem_rawRegion_six] at hg
    rcases hf with ⟨hf0, hf1, hf2, hf3 | hf3⟩ <;>
      rcases hg with ⟨hg0, hg1, hg2, hg3⟩
    all_goals linarith
  · intro h
    exact False.elim h

theorem rawRegion_inter_2_3 :
    rawRegion 2 ∩ rawRegion 3 = segment ℝ (rawPoint 1) (rawPoint 6) := by
  ext p
  constructor
  · rintro ⟨hf, hg⟩
    rw [mem_rawRegion_two] at hf
    rw [mem_rawRegion_three] at hg
    let t : ℝ := (p 1 - (-5)) / 5
    rcases hf with ⟨hf0, hf1, hf2, hf3 | hf3⟩ <;>
      rcases hg with ⟨hg0, hg1, hg2, hg3, hg4 | hg4⟩
    all_goals
      refine ⟨1 - t, t, ?_, ?_, by ring, ?_⟩
      · dsimp [t]
        linarith
      · dsimp [t]
        linarith
      · funext i
        fin_cases i <;> norm_num [t, rawPoint] <;> linarith
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    constructor
    · apply (mem_rawRegion_two _).mpr
      refine ⟨?_, ?_, ?_, Or.inl ?_⟩ <;> norm_num [rawPoint] <;> linarith
    · apply (mem_rawRegion_three _).mpr
      refine ⟨?_, ?_, ?_, ?_, Or.inr ?_⟩ <;> norm_num [rawPoint] <;> linarith

theorem rawRegion_inter_2_4 :
    rawRegion 2 ∩ rawRegion 4 = segment ℝ (rawPoint 6) (rawPoint 2) := by
  ext p
  constructor
  · rintro ⟨hf, hg⟩
    rw [mem_rawRegion_two] at hf
    rw [mem_rawRegion_four] at hg
    let t : ℝ := (0 - p 0) / 5
    rcases hf with ⟨hf0, hf1, hf2, hf3 | hf3⟩ <;>
      rcases hg with ⟨hg0, hg1, hg2, hg3, hg4 | hg4⟩
    all_goals
      refine ⟨1 - t, t, ?_, ?_, by ring, ?_⟩
      · dsimp [t]
        linarith
      · dsimp [t]
        linarith
      · funext i
        fin_cases i <;> norm_num [t, rawPoint] <;> linarith
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    constructor
    · apply (mem_rawRegion_two _).mpr
      refine ⟨?_, ?_, ?_, Or.inr ?_⟩ <;> norm_num [rawPoint] <;> linarith
    · apply (mem_rawRegion_four _).mpr
      refine ⟨?_, ?_, ?_, ?_, Or.inl ?_⟩ <;> norm_num [rawPoint] <;> linarith

theorem rawRegion_inter_2_5 : rawRegion 2 ∩ rawRegion 5 = ∅ := by
  ext p
  constructor
  · rintro ⟨hf, hg⟩
    rw [mem_rawRegion_two] at hf
    rw [mem_rawRegion_five] at hg
    rcases hf with ⟨hf0, hf1, hf2, hf3 | hf3⟩ <;>
      rcases hg with ⟨hg0, hg1, hg2, hg3, hg4 | hg4⟩
    all_goals linarith
  · intro h
    exact False.elim h

theorem rawRegion_inter_2_6 : rawRegion 2 ∩ rawRegion 6 = ∅ := by
  ext p
  constructor
  · rintro ⟨hf, hg⟩
    rw [mem_rawRegion_two] at hf
    rw [mem_rawRegion_six] at hg
    rcases hf with ⟨hf0, hf1, hf2, hf3 | hf3⟩ <;>
      rcases hg with ⟨hg0, hg1, hg2, hg3⟩
    all_goals linarith
  · intro h
    exact False.elim h

theorem rawRegion_inter_3_4 :
    rawRegion 3 ∩ rawRegion 4 = segment ℝ (rawPoint 9) (rawPoint 6) := by
  ext p
  constructor
  · rintro ⟨hf, hg⟩
    rw [mem_rawRegion_three] at hf
    rw [mem_rawRegion_four] at hg
    let t : ℝ := (p 2 - (-11)) / 9
    rcases hf with ⟨hf0, hf1, hf2, hf3, hf4 | hf4⟩ <;>
      rcases hg with ⟨hg0, hg1, hg2, hg3, hg4 | hg4⟩
    all_goals
      refine ⟨1 - t, t, ?_, ?_, by ring, ?_⟩
      · dsimp [t]
        linarith
      · dsimp [t]
        linarith
      · funext i
        fin_cases i <;> norm_num [t, rawPoint] <;> linarith
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    constructor
    · apply (mem_rawRegion_three _).mpr
      refine ⟨?_, ?_, ?_, ?_, Or.inr ?_⟩ <;> norm_num [rawPoint] <;> linarith
    · apply (mem_rawRegion_four _).mpr
      refine ⟨?_, ?_, ?_, ?_, Or.inl ?_⟩ <;> norm_num [rawPoint] <;> linarith

theorem rawRegion_inter_3_5 :
    rawRegion 3 ∩ rawRegion 5 = segment ℝ (rawPoint 8) (rawPoint 5) := by
  ext p
  constructor
  · rintro ⟨hf, hg⟩
    rw [mem_rawRegion_three] at hf
    rw [mem_rawRegion_five] at hg
    let t : ℝ := (p 1 - (-11)) / 9
    rcases hf with ⟨hf0, hf1, hf2, hf3, hf4 | hf4⟩ <;>
      rcases hg with ⟨hg0, hg1, hg2, hg3, hg4 | hg4⟩
    all_goals
      refine ⟨1 - t, t, ?_, ?_, by ring, ?_⟩
      · dsimp [t]
        linarith
      · dsimp [t]
        linarith
      · funext i
        fin_cases i <;> norm_num [t, rawPoint] <;> linarith
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    constructor
    · apply (mem_rawRegion_three _).mpr
      refine ⟨?_, ?_, ?_, ?_, Or.inl ?_⟩ <;> norm_num [rawPoint] <;> linarith
    · apply (mem_rawRegion_five _).mpr
      refine ⟨?_, ?_, ?_, ?_, Or.inr ?_⟩ <;> norm_num [rawPoint] <;> linarith

theorem rawRegion_inter_3_6 :
    rawRegion 3 ∩ rawRegion 6 = segment ℝ (rawPoint 8) (rawPoint 9) := by
  ext p
  constructor
  · rintro ⟨hf, hg⟩
    rw [mem_rawRegion_three] at hf
    rw [mem_rawRegion_six] at hg
    let t : ℝ := (p 1 - (-11)) / 11
    rcases hf with ⟨hf0, hf1, hf2, hf3, hf4 | hf4⟩ <;>
      rcases hg with ⟨hg0, hg1, hg2, hg3⟩
    all_goals
      refine ⟨1 - t, t, ?_, ?_, by ring, ?_⟩
      · dsimp [t]
        linarith
      · dsimp [t]
        linarith
      · funext i
        fin_cases i <;> norm_num [t, rawPoint] <;> linarith
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    constructor
    · apply (mem_rawRegion_three _).mpr
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · norm_num [rawPoint] <;> linarith
      · norm_num [rawPoint] <;> linarith
      · norm_num [rawPoint] <;> linarith
      · norm_num [rawPoint] <;> linarith
      · norm_num [rawPoint]
        by_contra! h
        exact (by linarith [h.1, h.2] : False)
    · apply (mem_rawRegion_six _).mpr
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [rawPoint] <;> linarith

theorem rawRegion_inter_4_5 :
    rawRegion 4 ∩ rawRegion 5 = segment ℝ (rawPoint 7) (rawPoint 4) := by
  ext p
  constructor
  · rintro ⟨hf, hg⟩
    rw [mem_rawRegion_four] at hf
    rw [mem_rawRegion_five] at hg
    let t : ℝ := (p 0 - (-11)) / 9
    rcases hf with ⟨hf0, hf1, hf2, hf3, hf4 | hf4⟩ <;>
      rcases hg with ⟨hg0, hg1, hg2, hg3, hg4 | hg4⟩
    all_goals
      refine ⟨1 - t, t, ?_, ?_, by ring, ?_⟩
      · dsimp [t]
        linarith
      · dsimp [t]
        linarith
      · funext i
        fin_cases i <;> norm_num [t, rawPoint] <;> linarith
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    constructor
    · apply (mem_rawRegion_four _).mpr
      refine ⟨?_, ?_, ?_, ?_, Or.inr ?_⟩ <;> norm_num [rawPoint] <;> linarith
    · apply (mem_rawRegion_five _).mpr
      refine ⟨?_, ?_, ?_, ?_, Or.inl ?_⟩ <;> norm_num [rawPoint] <;> linarith

theorem rawRegion_inter_4_6 :
    rawRegion 4 ∩ rawRegion 6 = segment ℝ (rawPoint 9) (rawPoint 7) := by
  ext p
  constructor
  · rintro ⟨hf, hg⟩
    rw [mem_rawRegion_four] at hf
    rw [mem_rawRegion_six] at hg
    let t : ℝ := (0 - p 0) / 11
    rcases hf with ⟨hf0, hf1, hf2, hf3, hf4 | hf4⟩ <;>
      rcases hg with ⟨hg0, hg1, hg2, hg3⟩
    all_goals
      refine ⟨1 - t, t, ?_, ?_, by ring, ?_⟩
      · dsimp [t]
        linarith
      · dsimp [t]
        linarith
      · funext i
        fin_cases i <;> norm_num [t, rawPoint] <;> linarith
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    constructor
    · apply (mem_rawRegion_four _).mpr
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · norm_num [rawPoint] <;> linarith
      · norm_num [rawPoint] <;> linarith
      · norm_num [rawPoint] <;> linarith
      · norm_num [rawPoint] <;> linarith
      · norm_num [rawPoint]
        by_contra! h
        exact (by linarith [h.1, h.2] : False)
    · apply (mem_rawRegion_six _).mpr
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [rawPoint] <;> linarith

theorem rawRegion_inter_5_6 :
    rawRegion 5 ∩ rawRegion 6 = segment ℝ (rawPoint 7) (rawPoint 8) := by
  ext p
  constructor
  · rintro ⟨hf, hg⟩
    rw [mem_rawRegion_five] at hf
    rw [mem_rawRegion_six] at hg
    let t : ℝ := (p 0 - (-11)) / 11
    rcases hf with ⟨hf0, hf1, hf2, hf3, hf4 | hf4⟩ <;>
      rcases hg with ⟨hg0, hg1, hg2, hg3⟩
    all_goals
      refine ⟨1 - t, t, ?_, ?_, by ring, ?_⟩
      · dsimp [t]
        linarith
      · dsimp [t]
        linarith
      · funext i
        fin_cases i <;> norm_num [t, rawPoint] <;> linarith
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    constructor
    · apply (mem_rawRegion_five _).mpr
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · norm_num [rawPoint] <;> linarith
      · norm_num [rawPoint] <;> linarith
      · norm_num [rawPoint] <;> linarith
      · norm_num [rawPoint] <;> linarith
      · norm_num [rawPoint]
        by_contra! h
        exact (by linarith [h.1, h.2] : False)
    · apply (mem_rawRegion_six _).mpr
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [rawPoint] <;> linarith

def rawCommonCell (f g : Fin 7) : Set Space :=
  convexHull ℝ (rawPoint ''
    ((Incidence.commonVertices (faceCycle f) (faceCycle g)).toFinset : Set Nat))

theorem rawCommonCell_symm (f g : Fin 7) : rawCommonCell f g = rawCommonCell g f := by
  have hcommon : (Incidence.commonVertices (faceCycle f) (faceCycle g)).toFinset =
      (Incidence.commonVertices (faceCycle g) (faceCycle f)).toFinset := by
    ext v
    simp [Incidence.commonVertices, and_comm]
  simp only [rawCommonCell, hcommon]

theorem rawRegion_pair_intersection_of_lt (f g : Fin 7) (hfg : f.val < g.val) :
    rawRegion f ∩ rawRegion g = rawCommonCell f g := by
  fin_cases f <;> fin_cases g <;> norm_num at hfg
  · simpa [rawCommonCell, faceCycle, surfaceIncidence, Incidence.commonVertices,
      convexHull_pair, List.getD_eq_getElem?_getD] using rawRegion_inter_0_1
  · simpa [rawCommonCell, faceCycle, surfaceIncidence, Incidence.commonVertices,
      convexHull_pair, List.getD_eq_getElem?_getD] using rawRegion_inter_0_2
  · simpa [rawCommonCell, faceCycle, surfaceIncidence, Incidence.commonVertices,
      convexHull_pair, List.getD_eq_getElem?_getD] using rawRegion_inter_0_3
  · simpa [rawCommonCell, faceCycle, surfaceIncidence, Incidence.commonVertices,
      convexHull_pair, List.getD_eq_getElem?_getD] using rawRegion_inter_0_4
  · simpa [rawCommonCell, faceCycle, surfaceIncidence, Incidence.commonVertices,
      convexHull_pair, List.getD_eq_getElem?_getD] using rawRegion_inter_0_5
  · simpa [rawCommonCell, faceCycle, surfaceIncidence, Incidence.commonVertices,
      convexHull_pair, List.getD_eq_getElem?_getD] using rawRegion_inter_0_6
  · simpa [rawCommonCell, faceCycle, surfaceIncidence, Incidence.commonVertices,
      convexHull_pair, List.getD_eq_getElem?_getD] using rawRegion_inter_1_2
  · simpa [rawCommonCell, faceCycle, surfaceIncidence, Incidence.commonVertices,
      convexHull_pair, List.getD_eq_getElem?_getD] using rawRegion_inter_1_3
  · simpa [rawCommonCell, faceCycle, surfaceIncidence, Incidence.commonVertices,
      convexHull_pair, List.getD_eq_getElem?_getD] using rawRegion_inter_1_4
  · simpa [rawCommonCell, faceCycle, surfaceIncidence, Incidence.commonVertices,
      convexHull_pair, List.getD_eq_getElem?_getD] using rawRegion_inter_1_5
  · simpa [rawCommonCell, faceCycle, surfaceIncidence, Incidence.commonVertices,
      convexHull_pair, List.getD_eq_getElem?_getD] using rawRegion_inter_1_6
  · simpa [rawCommonCell, faceCycle, surfaceIncidence, Incidence.commonVertices,
      convexHull_pair, List.getD_eq_getElem?_getD] using rawRegion_inter_2_3
  · simpa [rawCommonCell, faceCycle, surfaceIncidence, Incidence.commonVertices,
      convexHull_pair, List.getD_eq_getElem?_getD] using rawRegion_inter_2_4
  · simpa [rawCommonCell, faceCycle, surfaceIncidence, Incidence.commonVertices,
      convexHull_pair, List.getD_eq_getElem?_getD] using rawRegion_inter_2_5
  · simpa [rawCommonCell, faceCycle, surfaceIncidence, Incidence.commonVertices,
      convexHull_pair, List.getD_eq_getElem?_getD] using rawRegion_inter_2_6
  · simpa [rawCommonCell, faceCycle, surfaceIncidence, Incidence.commonVertices,
      convexHull_pair, List.getD_eq_getElem?_getD] using rawRegion_inter_3_4
  · simpa [rawCommonCell, faceCycle, surfaceIncidence, Incidence.commonVertices,
      convexHull_pair, List.getD_eq_getElem?_getD] using rawRegion_inter_3_5
  · simpa [rawCommonCell, faceCycle, surfaceIncidence, Incidence.commonVertices,
      convexHull_pair, List.getD_eq_getElem?_getD] using rawRegion_inter_3_6
  · simpa [rawCommonCell, faceCycle, surfaceIncidence, Incidence.commonVertices,
      convexHull_pair, List.getD_eq_getElem?_getD] using rawRegion_inter_4_5
  · simpa [rawCommonCell, faceCycle, surfaceIncidence, Incidence.commonVertices,
      convexHull_pair, List.getD_eq_getElem?_getD] using rawRegion_inter_4_6
  · simpa [rawCommonCell, faceCycle, surfaceIncidence, Incidence.commonVertices,
      convexHull_pair, List.getD_eq_getElem?_getD] using rawRegion_inter_5_6

theorem rawRegion_pair_intersection (f g : Fin 7) (hne : f ≠ g) :
    rawRegion f ∩ rawRegion g = rawCommonCell f g := by
  have hvals : f.val ≠ g.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hvals with hfg | hgf
  · exact rawRegion_pair_intersection_of_lt f g hfg
  · rw [Set.inter_comm, rawCommonCell_symm f g]
    exact rawRegion_pair_intersection_of_lt g f hgf

theorem spatialScale_rawPoint (v : Nat) : spatialScale (rawPoint v) = surfacePoint v := rfl

theorem spatialScale_rawCommonCell (f g : Fin 7) :
    spatialScale '' rawCommonCell f g =
      commonSpatialCell surfaceIncidence surfacePoint f g := by
  change spatialScale.toAffineMap '' rawCommonCell f g = _
  rw [rawCommonCell, spatialScale.toAffineMap.image_convexHull]
  simp only [Set.image_image, commonSpatialCell, faceCycle]
  rw [show (fun x => spatialScale.toAffineMap (rawPoint x)) = surfacePoint from
    funext spatialScale_rawPoint]

/-- Distinct actual face images have precisely their original common
cell as intersection, so no additional spatial contact is present. -/
theorem surfaceChart_pair_intersection (f g : Fin 7) (hne : f ≠ g) :
    (surfaceChart f '' planarRegion f) ∩ (surfaceChart g '' planarRegion g) =
      commonSpatialCell surfaceIncidence surfacePoint f g := by
  rw [surfaceChart_image, surfaceChart_image,
    ← Set.image_inter spatialScale.injective, rawRegion_pair_intersection f g hne,
    spatialScale_rawCommonCell]

end Ununfoldability.Vertex.SevenFace

end
