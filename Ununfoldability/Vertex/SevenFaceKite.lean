module

public import Ununfoldability.Vertex.SevenFacePentagon

@[expose] public section

noncomputable section

/-!
# The intact light kite in the seven-face example

The two explicit closed triangles prove regular closure and supply the
original incident edges at the left convex corner.  These are the inputs
to the algebraic `X`-hinge obstruction.  Uncompiled draft.
-/

namespace Ununfoldability.Vertex.SevenFace

open Set

def kiteA : Plane := (0, 4 * kiteHeight)
def kiteL : Plane := (-5, -kiteHeight)
def kiteR : Plane := (5, -kiteHeight)

def kiteLeftRows : Fin 3 → PlaneHalfspace :=
  ![⟨1, 0, 0⟩, ⟨kiteHeight, -5, 0⟩, ⟨-kiteHeight, 1, 4 * kiteHeight⟩]

def kiteRightRows : Fin 3 → PlaneHalfspace :=
  ![⟨-1, 0, 0⟩, ⟨-kiteHeight, -5, 0⟩, ⟨kiteHeight, 1, 4 * kiteHeight⟩]

theorem mem_kiteLeft_iff (p : Plane) :
    p ∈ halfspaceRegion kiteLeftRows ↔
      p.1 ≤ 0 ∧ kiteHeight * p.1 ≤ 5 * p.2 ∧
        p.2 - kiteHeight * p.1 ≤ 4 * kiteHeight := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    norm_num [kiteLeftRows] at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i <;> dsimp [kiteLeftRows] <;> linarith

theorem mem_kiteRight_iff (p : Plane) :
    p ∈ halfspaceRegion kiteRightRows ↔
      0 ≤ p.1 ∧ -kiteHeight * p.1 ≤ 5 * p.2 ∧
        p.2 + kiteHeight * p.1 ≤ 4 * kiteHeight := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    norm_num [kiteRightRows] at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i <;> dsimp [kiteRightRows] <;> linarith

theorem kiteRegion_eq_halves :
    kiteRegion = halfspaceRegion kiteLeftRows ∪ halfspaceRegion kiteRightRows := by
  ext p
  rw [Set.mem_union, mem_kiteLeft_iff, mem_kiteRight_iff]
  constructor
  · intro hp
    rcases le_total p.1 0 with hx | hx
    · left
      change -kiteHeight * |p.1| ≤ 5 * p.2 ∧
        p.2 + kiteHeight * |p.1| ≤ 4 * kiteHeight at hp
      rw [abs_of_nonpos hx] at hp
      exact ⟨hx, by nlinarith [hp.1], by nlinarith [hp.2]⟩
    · right
      change -kiteHeight * |p.1| ≤ 5 * p.2 ∧
        p.2 + kiteHeight * |p.1| ≤ 4 * kiteHeight at hp
      rw [abs_of_nonneg hx] at hp
      exact ⟨hx, hp⟩
  · rintro (⟨hx, hl, hu⟩ | ⟨hx, hl, hu⟩)
    · change -kiteHeight * |p.1| ≤ 5 * p.2 ∧
        p.2 + kiteHeight * |p.1| ≤ 4 * kiteHeight
      rw [abs_of_nonpos hx]
      constructor <;> nlinarith
    · change -kiteHeight * |p.1| ≤ 5 * p.2 ∧
        p.2 + kiteHeight * |p.1| ≤ 4 * kiteHeight
      rw [abs_of_nonneg hx]
      exact ⟨hl, hu⟩

theorem kiteLeft_regularClosed :
    closure (interior (halfspaceRegion kiteLeftRows)) = halfspaceRegion kiteLeftRows := by
  apply halfspaceRegion_regularClosed kiteLeftRows (p := (-5 / 3, kiteHeight))
  intro i
  fin_cases i <;> dsimp [kiteLeftRows] <;> nlinarith [kiteHeight_pos]

theorem kiteRight_regularClosed :
    closure (interior (halfspaceRegion kiteRightRows)) = halfspaceRegion kiteRightRows := by
  apply halfspaceRegion_regularClosed kiteRightRows (p := (5 / 3, kiteHeight))
  intro i
  fin_cases i <;> dsimp [kiteRightRows] <;> nlinarith [kiteHeight_pos]

theorem kiteRegion_closed : IsClosed kiteRegion := by
  rw [kiteRegion_eq_halves]
  exact (halfspaceRegion_closed _).union (halfspaceRegion_closed _)

theorem kiteRegion_regularClosed : closure (interior kiteRegion) = kiteRegion := by
  rw [kiteRegion_eq_halves]
  exact regularClosed_union (halfspaceRegion_closed _) (halfspaceRegion_closed _)
    kiteLeft_regularClosed kiteRight_regularClosed

theorem kite_L_A_edge : segment ℝ kiteL kiteA ⊆ kiteRegion := by
  rw [kiteRegion_eq_halves]
  apply Set.Subset.trans ((halfspaceRegion_convex kiteLeftRows).segment_subset ?_ ?_)
    Set.subset_union_left
  · intro i
    fin_cases i <;> dsimp [kiteLeftRows, kiteL] <;> nlinarith [kiteHeight_pos]
  · intro i
    fin_cases i <;> dsimp [kiteLeftRows, kiteA] <;> nlinarith [kiteHeight_pos]

theorem kite_L_zero_edge : segment ℝ kiteL (0 : Plane) ⊆ kiteRegion := by
  rw [kiteRegion_eq_halves]
  apply Set.Subset.trans ((halfspaceRegion_convex kiteLeftRows).segment_subset ?_ ?_)
    Set.subset_union_left
  · intro i
    fin_cases i <;> dsimp [kiteLeftRows, kiteL] <;> nlinarith [kiteHeight_pos]
  · intro i
    fin_cases i <;> dsimp [kiteLeftRows] <;> nlinarith [kiteHeight_pos]

end Ununfoldability.Vertex.SevenFace

end
