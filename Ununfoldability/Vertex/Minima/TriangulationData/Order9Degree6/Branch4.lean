module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree6.Witnesses

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree6

open TriangulationSearch

def search_4 : List Tri := sort3 4 1 2 :: (fanL 6)

def search_4_3 : List Tri := sort3 3 1 4 :: search_4

theorem search_4_3_checked :
    checkLF 9 6 (fanL 6) (acceptL targets witnessesL hints 9)
      12 (search_4_3) = true := by
  decide +kernel

def search_4_5 : List Tri := sort3 5 1 4 :: search_4

theorem search_4_5_checked :
    checkLF 9 6 (fanL 6) (acceptL targets witnessesL hints 9)
      12 (search_4_5) = true := by
  decide +kernel

def search_4_6 : List Tri := sort3 6 1 4 :: search_4

theorem search_4_6_checked :
    checkLF 9 6 (fanL 6) (acceptL targets witnessesL hints 9)
      12 (search_4_6) = true := by
  decide +kernel

def search_4_7 : List Tri := sort3 7 1 4 :: search_4

theorem search_4_7_checked :
    checkLF 9 6 (fanL 6) (acceptL targets witnessesL hints 9)
      12 (search_4_7) = true := by
  decide +kernel

def search_4_8 : List Tri := sort3 8 1 4 :: search_4

theorem search_4_8_checked :
    checkLF 9 6 (fanL 6) (acceptL targets witnessesL hints 9)
      12 (search_4_8) = true := by
  decide +kernel

theorem search_4_checked :
    checkLF 9 6 (fanL 6) (acceptL targets witnessesL hints 9)
      13 (search_4) = true := by
  exact checkLF_succ_of_kids (edge := (1, 4)) [3, 5, 6, 7, 8] (by decide +kernel)
    (List.forall_mem_cons.mpr ⟨search_4_3_checked,
      List.forall_mem_cons.mpr ⟨search_4_5_checked,
      List.forall_mem_cons.mpr ⟨search_4_6_checked,
      List.forall_mem_cons.mpr ⟨search_4_7_checked,
      List.forall_mem_cons.mpr ⟨search_4_8_checked,
      List.forall_mem_nil _⟩⟩⟩⟩⟩)

end Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree6
