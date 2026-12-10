module

public import Ununfoldability.Vertex.Minima.TriangulationData.Targets

@[expose] public section

/-! Literal witnesses; the kernel check below is draft proof text only. -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order4Degree3

open TriangulationSearch

def witnesses : List LeafWitness := [
  ⟨4, 3, {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}}, 0, [0, 1, 2, 3]⟩
]

theorem witnesses_valid : ∀ w ∈ witnesses, ValidWitness targets w := by
  decide +kernel

theorem search_checked :
    check 4 3 (fan 3) (accept targets witnesses 4)
      (2 * 4 - 4) (fan 3) = true := by
  decide +kernel

end Ununfoldability.Vertex.Minima.TriangulationData.Order4Degree3
