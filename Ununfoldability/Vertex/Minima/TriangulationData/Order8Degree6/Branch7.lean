module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree6.Witnesses

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree6

open TriangulationSearch

def search_7 : List Tri := sort3 7 1 2 :: (fanL 6)

def search_7_3 : List Tri := sort3 3 1 6 :: search_7

theorem search_7_3_checked :
    checkLF 8 6 (fanL 6) (acceptL targets witnessesL hints 8)
      10 (search_7_3) = true := by
  decide +kernel

def search_7_4 : List Tri := sort3 4 1 6 :: search_7

theorem search_7_4_checked :
    checkLF 8 6 (fanL 6) (acceptL targets witnessesL hints 8)
      10 (search_7_4) = true := by
  decide +kernel

def search_7_5 : List Tri := sort3 5 1 6 :: search_7

theorem search_7_5_checked :
    checkLF 8 6 (fanL 6) (acceptL targets witnessesL hints 8)
      10 (search_7_5) = true := by
  decide +kernel

def search_7_7 : List Tri := sort3 7 1 6 :: search_7

theorem search_7_7_checked :
    checkLF 8 6 (fanL 6) (acceptL targets witnessesL hints 8)
      10 (search_7_7) = true := by
  decide +kernel

theorem search_7_checked :
    checkLF 8 6 (fanL 6) (acceptL targets witnessesL hints 8)
      11 (search_7) = true := by
  exact checkLF_succ_of_kids (edge := (1, 6)) [3, 4, 5, 7] (by decide +kernel)
    (List.forall_mem_cons.mpr ⟨search_7_3_checked,
      List.forall_mem_cons.mpr ⟨search_7_4_checked,
      List.forall_mem_cons.mpr ⟨search_7_5_checked,
      List.forall_mem_cons.mpr ⟨search_7_7_checked,
      List.forall_mem_nil _⟩⟩⟩⟩)

end Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree6
