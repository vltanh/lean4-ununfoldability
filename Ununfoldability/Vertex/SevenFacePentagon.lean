module

public import Ununfoldability.Vertex.SevenFaceHinge
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

/-!
# The actual moving pentagon in the seven-face example

Three explicit closed triangles fill the pentagon with cyclic vertices
`(-13,-9), (9,-9), (0,0), (-2,-8), (-4,0)`.  This file supplies the
regular-closure and original-edge facts required by the universal rotation
obstruction.  The facts are proved from the literal linear inequalities;
there is no local-angle or overlap premise.  Uncompiled draft.
-/

namespace Ununfoldability.Vertex.SevenFace

open Set

structure PlaneHalfspace where
  x : ℝ
  y : ℝ
  bound : ℝ

def halfspaceRegion {n : Nat} (rows : Fin n → PlaneHalfspace) : Set Plane :=
  {p | ∀ i, (rows i).x * p.1 + (rows i).y * p.2 ≤ (rows i).bound}

theorem halfspaceRegion_closed {n : Nat} (rows : Fin n → PlaneHalfspace) :
    IsClosed (halfspaceRegion rows) := by
  change IsClosed {p : Plane | ∀ i,
    (rows i).x * p.1 + (rows i).y * p.2 ≤ (rows i).bound}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const

theorem halfspaceRegion_convex {n : Nat} (rows : Fin n → PlaneHalfspace) :
    Convex ℝ (halfspaceRegion rows) := by
  intro p hp q hq a b ha hb hab i
  have ha' := mul_le_mul_of_nonneg_left (hp i) ha
  have hb' := mul_le_mul_of_nonneg_left (hq i) hb
  change (rows i).x * (a * p.1 + b * q.1) +
    (rows i).y * (a * p.2 + b * q.2) ≤ (rows i).bound
  calc
    _ = a * ((rows i).x * p.1 + (rows i).y * p.2) +
        b * ((rows i).x * q.1 + (rows i).y * q.2) := by ring
    _ ≤ a * (rows i).bound + b * (rows i).bound := add_le_add ha' hb'
    _ = (a + b) * (rows i).bound := by ring
    _ = (rows i).bound := by rw [hab, one_mul]

theorem mem_interior_halfspaceRegion_of_strict {n : Nat}
    (rows : Fin n → PlaneHalfspace) {p : Plane}
    (hp : ∀ i, (rows i).x * p.1 + (rows i).y * p.2 < (rows i).bound) :
    p ∈ interior (halfspaceRegion rows) := by
  let U : Set Plane := {q | ∀ i,
    (rows i).x * q.1 + (rows i).y * q.2 < (rows i).bound}
  have ho : IsOpen U := by
    dsimp [U]
    simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) continuous_const
  have hsub : U ⊆ halfspaceRegion rows := fun _ h i => (h i).le
  exact interior_maximal hsub ho hp

theorem halfspaceRegion_regularClosed {n : Nat} (rows : Fin n → PlaneHalfspace)
    {p : Plane}
    (hp : ∀ i, (rows i).x * p.1 + (rows i).y * p.2 < (rows i).bound) :
    closure (interior (halfspaceRegion rows)) = halfspaceRegion rows := by
  rw [(halfspaceRegion_convex rows).closure_interior_eq_closure_of_nonempty_interior
    ⟨p, mem_interior_halfspaceRegion_of_strict rows hp⟩]
  exact (halfspaceRegion_closed rows).closure_eq

theorem regularClosed_union {A B : Set Plane}
    (hAc : IsClosed A) (hBc : IsClosed B)
    (hA : closure (interior A) = A) (hB : closure (interior B) = B) :
    closure (interior (A ∪ B)) = A ∪ B := by
  apply Set.Subset.antisymm
  · exact closure_minimal interior_subset (hAc.union hBc)
  · rintro p (hp | hp)
    · exact closure_mono (interior_mono (Set.subset_union_left : A ⊆ A ∪ B))
        (hA.symm ▸ hp)
    · exact closure_mono (interior_mono (Set.subset_union_right : B ⊆ A ∪ B))
        (hB.symm ▸ hp)

/-- Triangle with vertices `(-13,-9), (9,-9), (-2,-8)`. -/
def pentagonBottomRows : Fin 3 → PlaneHalfspace :=
  ![⟨0, -1, 9⟩, ⟨-1, 11, -86⟩, ⟨1, 11, -90⟩]

/-- Triangle with vertices `(9,-9), (0,0), (-2,-8)`. -/
def pentagonRightRows : Fin 3 → PlaneHalfspace :=
  ![⟨1, 1, 0⟩, ⟨-4, 1, 0⟩, ⟨-1, -11, 90⟩]

/-- Triangle with vertices `(-13,-9), (-2,-8), (-4,0)`. -/
def pentagonLeftRows : Fin 3 → PlaneHalfspace :=
  ![⟨1, -11, 86⟩, ⟨4, 1, -16⟩, ⟨-1, 1, 4⟩]

def pentagonRegion : Set Plane :=
  (halfspaceRegion pentagonBottomRows ∪ halfspaceRegion pentagonRightRows) ∪
    halfspaceRegion pentagonLeftRows

theorem pentagonRegion_closed : IsClosed pentagonRegion :=
  ((halfspaceRegion_closed _).union (halfspaceRegion_closed _)).union
    (halfspaceRegion_closed _)

theorem pentagonBottom_regularClosed :
    closure (interior (halfspaceRegion pentagonBottomRows)) =
      halfspaceRegion pentagonBottomRows := by
  apply halfspaceRegion_regularClosed pentagonBottomRows (p := (-2, -26 / 3))
  intro i
  fin_cases i <;> norm_num [pentagonBottomRows]

theorem pentagonRight_regularClosed :
    closure (interior (halfspaceRegion pentagonRightRows)) =
      halfspaceRegion pentagonRightRows := by
  apply halfspaceRegion_regularClosed pentagonRightRows (p := (7 / 3, -17 / 3))
  intro i
  fin_cases i <;> norm_num [pentagonRightRows]

theorem pentagonLeft_regularClosed :
    closure (interior (halfspaceRegion pentagonLeftRows)) =
      halfspaceRegion pentagonLeftRows := by
  apply halfspaceRegion_regularClosed pentagonLeftRows (p := (-19 / 3, -17 / 3))
  intro i
  fin_cases i <;> norm_num [pentagonLeftRows]

theorem pentagonRegion_regularClosed :
    closure (interior pentagonRegion) = pentagonRegion := by
  exact regularClosed_union
    ((halfspaceRegion_closed _).union (halfspaceRegion_closed _))
    (halfspaceRegion_closed _)
    (regularClosed_union (halfspaceRegion_closed _) (halfspaceRegion_closed _)
      pentagonBottom_regularClosed pentagonRight_regularClosed)
    pentagonLeft_regularClosed

theorem pentagon_zero_X_edge : segment ℝ (0 : Plane) pentagonX ⊆ pentagonRegion := by
  apply Set.Subset.trans ((halfspaceRegion_convex pentagonRightRows).segment_subset ?_ ?_)
    (fun _ h => Or.inl (Or.inr h))
  · intro i
    fin_cases i <;> norm_num [pentagonRightRows]
  · intro i
    fin_cases i <;> norm_num [pentagonRightRows, pentagonX]

theorem pentagon_zero_Z_edge : segment ℝ (0 : Plane) pentagonZ ⊆ pentagonRegion := by
  apply Set.Subset.trans ((halfspaceRegion_convex pentagonRightRows).segment_subset ?_ ?_)
    (fun _ h => Or.inl (Or.inr h))
  · intro i
    fin_cases i <;> norm_num [pentagonRightRows]
  · intro i
    fin_cases i <;> norm_num [pentagonRightRows, pentagonZ]

theorem pentagon_W_X_edge : segment ℝ pentagonW pentagonX ⊆ pentagonRegion := by
  apply Set.Subset.trans ((halfspaceRegion_convex pentagonLeftRows).segment_subset ?_ ?_)
    (fun _ h => Or.inr h)
  · intro i
    fin_cases i <;> norm_num [pentagonLeftRows, pentagonW]
  · intro i
    fin_cases i <;> norm_num [pentagonLeftRows, pentagonX]

/-- All rotations of the actual intact pentagon overlap the fixed kite. -/
theorem kite_overlaps_rotated_pentagon (d : SupportDirection) :
    (interior kiteRegion ∩ interior (d.rotation '' pentagonRegion)).Nonempty :=
  kite_overlaps_rotated_pentagon_edges pentagonRegion pentagonRegion_regularClosed
    pentagon_zero_X_edge pentagon_zero_Z_edge pentagon_W_X_edge d

/-- The same unconditional assertion for reflected rotations. -/
theorem kite_overlaps_reflected_pentagon (d : SupportDirection) :
    (interior kiteRegion ∩
      interior (kiteReflection '' (d.rotation '' pentagonRegion))).Nonempty :=
  kite_overlaps_reflected_pentagon_edges pentagonRegion pentagonRegion_regularClosed
    pentagon_zero_X_edge pentagon_zero_Z_edge pentagon_W_X_edge d

end Ununfoldability.Vertex.SevenFace

end
