module

public import Ununfoldability.Vertex.Minima.TriangulationData.Targets

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order4Degree3

open TriangulationSearch

def witnessesL : List LeafWitnessL := [
  ⟨4, 3, [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)], 0, [0, 1, 2, 3]⟩
]

def witnesses : List LeafWitness := witnessesL.map LeafWitnessL.toWitness

def hints : List (List Tri × LeafHint) := [
  ([(1, 2, 3), (0, 1, 2), (0, 2, 3), (0, 1, 3)], .witness 0)
]

theorem search_checkedLF :
    checkLF 4 3 (fanL 3) (acceptL targets witnessesL hints 4)
      4 (fanL 3) = true := by
  decide +kernel

theorem search_checkedL :
    checkL 4 3 (fanL 3) (acceptL targets witnessesL hints 4)
      4 (fanL 3) = true := by
  rw [← checkLF_eq (by decide)]
  exact search_checkedLF

theorem search_checked :
    check 4 3 (fan 3) (accept targets witnesses 4) 4 (fan 3) = true := by
  have h := checkL_sound (accept := accept targets witnesses 4) (by decide +kernel)
    (fun _ hl h => acceptL_sound hl h) 4 (fanL 3) (by decide +kernel)
    search_checkedL
  rwa [decodeC_fanL] at h

end Ununfoldability.Vertex.Minima.TriangulationData.Order4Degree3
