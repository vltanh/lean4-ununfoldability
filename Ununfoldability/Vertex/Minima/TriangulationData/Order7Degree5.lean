module

public import Ununfoldability.Vertex.Minima.TriangulationData.Targets

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree5

open TriangulationSearch

def witnessesL : List LeafWitnessL := [
  ⟨7, 5, [(0, 1, 2), (0, 1, 5), (0, 2, 3), (0, 3, 4), (0, 4, 5), (1, 2, 3), (1, 3, 6), (1, 5, 6), (3, 4, 6), (4, 5, 6)], 8, [4, 1, 2, 3, 0, 5, 6]⟩,
  ⟨7, 5, [(0, 1, 2), (0, 1, 5), (0, 2, 3), (0, 3, 4), (0, 4, 5), (1, 2, 5), (2, 3, 6), (2, 5, 6), (3, 4, 6), (4, 5, 6)], 8, [4, 2, 3, 0, 5, 1, 6]⟩,
  ⟨7, 5, [(0, 1, 2), (0, 1, 5), (0, 2, 3), (0, 3, 4), (0, 4, 5), (1, 2, 6), (1, 4, 5), (1, 4, 6), (2, 3, 6), (3, 4, 6)], 8, [4, 3, 0, 5, 1, 2, 6]⟩,
  ⟨7, 5, [(0, 1, 2), (0, 1, 5), (0, 2, 3), (0, 3, 4), (0, 4, 5), (1, 2, 6), (1, 5, 6), (2, 3, 4), (2, 4, 6), (4, 5, 6)], 8, [3, 0, 4, 2, 1, 6, 5]⟩,
  ⟨7, 5, [(0, 1, 2), (0, 1, 5), (0, 2, 3), (0, 3, 4), (0, 4, 5), (1, 2, 6), (1, 5, 6), (2, 3, 6), (3, 4, 5), (3, 5, 6)], 8, [3, 0, 6, 1, 2, 4, 5]⟩,
  ⟨7, 5, [(0, 1, 2), (0, 1, 5), (0, 2, 3), (0, 3, 4), (0, 4, 5), (1, 2, 6), (1, 5, 6), (2, 3, 6), (3, 4, 6), (4, 5, 6)], 5, [0, 2, 3, 6, 5, 4, 1]⟩
]

def witnesses : List LeafWitness := witnessesL.map LeafWitnessL.toWitness

def hints : List (List Tri × LeafHint) := [
  ([(1, 4, 5), (1, 3, 4), (1, 2, 3), (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 1, 5)], .short),
  ([(3, 4, 5), (1, 3, 5), (1, 2, 3), (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 1, 5)], .short),
  ([(4, 5, 6), (3, 4, 6), (1, 5, 6), (1, 3, 6), (1, 2, 3), (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 1, 5)], .witness 0),
  ([(2, 4, 5), (2, 3, 5), (1, 3, 5), (1, 3, 4), (1, 2, 4), (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 1, 5)], .rejected 6 0),
  ([(2, 3, 4), (1, 4, 5), (1, 2, 4), (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 1, 5)], .short),
  ([(2, 4, 5), (2, 3, 4), (1, 2, 5), (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 1, 5)], .short),
  ([(3, 4, 5), (2, 3, 5), (1, 2, 5), (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 1, 5)], .short),
  ([(4, 5, 6), (3, 4, 6), (2, 5, 6), (2, 3, 6), (1, 2, 5), (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 1, 5)], .witness 1),
  ([(3, 4, 6), (2, 3, 6), (1, 4, 6), (1, 4, 5), (1, 2, 6), (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 1, 5)], .witness 2),
  ([(4, 5, 6), (2, 4, 6), (2, 3, 4), (1, 5, 6), (1, 2, 6), (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 1, 5)], .witness 3),
  ([(3, 5, 6), (3, 4, 5), (2, 3, 6), (1, 5, 6), (1, 2, 6), (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 1, 5)], .witness 4),
  ([(4, 5, 6), (3, 4, 6), (2, 3, 6), (1, 5, 6), (1, 2, 6), (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 1, 5)], .witness 5)
]

theorem search_checkedLF :
    checkLF 7 5 (fanL 5) (acceptL targets witnessesL hints 7)
      10 (fanL 5) = true := by
  decide +kernel

theorem search_checkedL :
    checkL 7 5 (fanL 5) (acceptL targets witnessesL hints 7)
      10 (fanL 5) = true := by
  rw [← checkLF_eq (by decide)]
  exact search_checkedLF

theorem search_checked :
    check 7 5 (fan 5) (accept targets witnesses 7) 10 (fan 5) = true := by
  have h := checkL_sound (accept := accept targets witnesses 7) (by decide +kernel)
    (fun _ hl h => acceptL_sound hl h) 10 (fanL 5) (by decide +kernel)
    search_checkedL
  rwa [decodeC_fanL] at h

end Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree5
