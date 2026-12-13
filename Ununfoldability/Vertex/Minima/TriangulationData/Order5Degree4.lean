module

public import Ununfoldability.Vertex.Minima.TriangulationData.Targets

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order5Degree4

open TriangulationSearch

def witnessesL : List LeafWitnessL := [
  ⟨5, 4, [(0, 1, 2), (0, 1, 4), (0, 2, 3), (0, 3, 4), (1, 2, 3), (1, 3, 4)], 1, [3, 1, 0, 4, 2]⟩,
  ⟨5, 4, [(0, 1, 2), (0, 1, 4), (0, 2, 3), (0, 3, 4), (1, 2, 4), (2, 3, 4)], 1, [1, 0, 3, 2, 4]⟩
]

def witnesses : List LeafWitness := witnessesL.map LeafWitnessL.toWitness

def hints : List (List Tri × LeafHint) := [
  ([(1, 3, 4), (1, 2, 3), (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 1, 4)], .witness 0),
  ([(2, 3, 4), (1, 2, 4), (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 1, 4)], .witness 1)
]

theorem search_checkedLF :
    checkLF 5 4 (fanL 4) (acceptL targets witnessesL hints 5)
      6 (fanL 4) = true := by
  decide +kernel

theorem search_checkedL :
    checkL 5 4 (fanL 4) (acceptL targets witnessesL hints 5)
      6 (fanL 4) = true := by
  rw [← checkLF_eq (by decide)]
  exact search_checkedLF

theorem search_checked :
    check 5 4 (fan 4) (accept targets witnesses 5) 6 (fan 4) = true := by
  have h := checkL_sound (accept := accept targets witnesses 5) (by decide +kernel)
    (fun _ hl h => acceptL_sound hl h) 6 (fanL 4) (by decide +kernel)
    search_checkedL
  rwa [decodeC_fanL] at h

end Ununfoldability.Vertex.Minima.TriangulationData.Order5Degree4
