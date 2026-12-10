module

public import Ununfoldability.Vertex.Minima.StrictRefinementData
public import Ununfoldability.Vertex.Minima.RealizedHulls
public import Ununfoldability.Vertex.Minima.ResidualTetrahedral
public import Ununfoldability.Vertex.Minima.ResidualQuadrilateral
public import Ununfoldability.Vertex.Minima.Residual009
public import Ununfoldability.Vertex.Minima.Residual033
public import Ununfoldability.Vertex.Minima.Residual057
public import Ununfoldability.Vertex.Minima.Residual068

@[expose] public section

/-! Strong finite residual outputs. Shared corners retain their complete
triangular hulls; additional-pair cases retain the exact hull labels used
by the geometric lemmas. No geometric conclusion is part of the checker.
The finite proof expressions have not been executed. -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.ExactResidualData

abbrev entry (i : Fin 29) : ResidualEntry := ResidualData.entries.getD i.val default
abbrev table (i : Fin 29) := refinementTable (entry i).incidence (entry i).original
abbrev rotations (i : Fin 29) := StrictRefinementData.rotations.getD i.val []

def extraHulls (i : Fin 29) : List (List Nat) :=
  match i.val with
  | 0 => ResidualTetrahedral.hulls 0
  | 3 => ResidualTetrahedral.hulls 1
  | 5 => ResidualTetrahedral.hulls 2
  | 6 => ResidualQuadrilateral.hulls 0
  | 18 => ResidualTetrahedral.hulls 3
  | 19 => ResidualTetrahedral.hulls 4
  | 20 => ResidualQuadrilateral.hulls 1
  | 22 => List.ofFn (fun f => List.ofFn (Residual009.hull f))
  | 25 => List.ofFn (fun f => List.ofFn (Residual033.hull f))
  | 26 => List.ofFn (fun f => List.ofFn (Residual057.hull f))
  | 28 => List.ofFn (fun f => List.ofFn (Residual068.hull f))
  | _ => []

def ExtraHullInput (i : Fin 29) (a : Assignment) : Prop :=
  i.val ∈ ([0, 3, 5, 6, 18, 19, 20, 22, 25, 26, 28] : List Nat) ∧
  ∀ f : Fin (entry i).incidence.faces.length,
    CompleteHullModel ((entry i).incidence.faces.getD f.val [])
      (selectedModel (table i) a f.val) ∧
    (selectedModel (table i) a f.val).hull.toFinset =
      ((extraHulls i).getD f.val []).toFinset

instance (i : Fin 29) (a : Assignment) : Decidable (ExtraHullInput i a) := by
  unfold ExtraHullInput
  infer_instance

def Covered (i : Fin 29) (a : Assignment) : Prop :=
  (∃ t ∈ (entry i).trails,
    IsNoncrossingSupportTrail (entry i).incidence (table i) a (rotations i) t) ∨
  HullExcluded (entry i).incidence (table i) a ∨
  SharedTriangularCornerInput (entry i).incidence (table i) a ∨
  NotchInput (entry i).incidence (table i) a (entry i).notch ∨
  (ExtraHullInput i a ∧ HasAlternativeTrailsWith
    (fun t => IsRotationSystem (entry i).incidence (rotations i) ∧
      NoninterlacingTrail (rotations i) t)
    (entry i).incidence (table i) a (entry i).alternatives)

instance (i : Fin 29) (a : Assignment) : Decidable (Covered i a) := by
  unfold Covered IsNoncrossingSupportTrail HasAlternativeTrailsWith
    NoninterlacingTrail LocalNoninterlacing IsRotationSystem
  infer_instance

/-- Rechecks all 140 old refinement rows against the stronger geometric
inputs, without assuming the correctness of an exported outcome label. -/
theorem covered (i : Fin 29) (a : Assignment)
    (ha : a ∈ assignmentsFor (table i)) : Covered i a := by
  have hall : ∀ i : Fin 29, ∀ a ∈ assignmentsFor (table i), Covered i a := by
    intro i
    fin_cases i <;> decide +kernel
  exact hall i a ha

theorem shared_corner_complete (i : Fin 29) (a : Assignment)
    (ha : a ∈ assignmentsFor (table i))
    (h : SharedCornerInput (entry i).incidence (table i) a) :
    SharedTriangularCornerInput (entry i).incidence (table i) a := by
  have hall : ∀ i : Fin 29, ∀ a ∈ assignmentsFor (table i),
      SharedCornerInput (entry i).incidence (table i) a →
        SharedTriangularCornerInput (entry i).incidence (table i) a := by
    intro i
    fin_cases i <;> decide +kernel
  exact hall i a ha h

end Ununfoldability.Vertex.Minima.ExactResidualData
