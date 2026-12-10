module

public import Ununfoldability.Vertex.Minima.TriangulationData.Targets

@[expose] public section

/-! Literal witnesses; the kernel check below is draft proof text only. -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order5Degree4

open TriangulationSearch

def witnesses : List LeafWitness := [
  ⟨5, 4, {{0, 1, 2}, {0, 1, 4}, {0, 2, 3}, {0, 3, 4}, {1, 2, 3}, {1, 3, 4}}, 1, [3, 1, 0, 4, 2]⟩,
  ⟨5, 4, {{0, 1, 2}, {0, 1, 4}, {0, 2, 3}, {0, 3, 4}, {1, 2, 4}, {2, 3, 4}}, 1, [1, 0, 3, 2, 4]⟩
]

theorem witnesses_valid : ∀ w ∈ witnesses, ValidWitness targets w := by
  decide +kernel

theorem search_checked :
    check 5 4 (fan 4) (accept targets witnesses 5)
      (2 * 5 - 4) (fan 4) = true := by
  decide +kernel

end Ununfoldability.Vertex.Minima.TriangulationData.Order5Degree4
