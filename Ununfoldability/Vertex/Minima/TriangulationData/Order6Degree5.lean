module

public import Ununfoldability.Vertex.Minima.TriangulationData.Targets

@[expose] public section

/-! Literal witnesses; the kernel check below is draft proof text only. -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order6Degree5

open TriangulationSearch

def witnesses : List LeafWitness := [
  ⟨6, 5, {{0, 1, 2}, {0, 1, 5}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {1, 2, 3}, {1, 3, 4}, {1, 4, 5}}, 2, [4, 5, 1, 0, 2, 3]⟩,
  ⟨6, 5, {{0, 1, 2}, {0, 1, 5}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {1, 2, 3}, {1, 3, 5}, {3, 4, 5}}, 2, [4, 0, 1, 5, 3, 2]⟩,
  ⟨6, 5, {{0, 1, 2}, {0, 1, 5}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {1, 2, 4}, {1, 4, 5}, {2, 3, 4}}, 2, [4, 0, 2, 3, 5, 1]⟩,
  ⟨6, 5, {{0, 1, 2}, {0, 1, 5}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {1, 2, 5}, {2, 3, 4}, {2, 4, 5}}, 2, [4, 3, 5, 1, 0, 2]⟩,
  ⟨6, 5, {{0, 1, 2}, {0, 1, 5}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {1, 2, 5}, {2, 3, 5}, {3, 4, 5}}, 2, [4, 1, 0, 2, 3, 5]⟩
]

theorem witnesses_valid : ∀ w ∈ witnesses, ValidWitness targets w := by
  decide +kernel

theorem search_checked :
    check 6 5 (fan 5) (accept targets witnesses 6)
      (2 * 6 - 4) (fan 5) = true := by
  decide +kernel

end Ununfoldability.Vertex.Minima.TriangulationData.Order6Degree5
