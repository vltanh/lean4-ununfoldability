module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree8.Witnesses

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree8

open TriangulationSearch

def search_3 : List Tri := sort3 3 1 2 :: (fanL 8)

def search_3_4 : List Tri := sort3 4 1 3 :: search_3

theorem search_3_4_checked :
    checkLF 9 8 (fanL 8) (acceptL targets witnessesL hints 9)
      12 (search_3_4) = true := by
  decide +kernel

def search_3_5 : List Tri := sort3 5 1 3 :: search_3

theorem search_3_5_checked :
    checkLF 9 8 (fanL 8) (acceptL targets witnessesL hints 9)
      12 (search_3_5) = true := by
  decide +kernel

def search_3_6 : List Tri := sort3 6 1 3 :: search_3

theorem search_3_6_checked :
    checkLF 9 8 (fanL 8) (acceptL targets witnessesL hints 9)
      12 (search_3_6) = true := by
  decide +kernel

def search_3_7 : List Tri := sort3 7 1 3 :: search_3

theorem search_3_7_checked :
    checkLF 9 8 (fanL 8) (acceptL targets witnessesL hints 9)
      12 (search_3_7) = true := by
  decide +kernel

def search_3_8 : List Tri := sort3 8 1 3 :: search_3

theorem search_3_8_checked :
    checkLF 9 8 (fanL 8) (acceptL targets witnessesL hints 9)
      12 (search_3_8) = true := by
  decide +kernel

theorem search_3_checked :
    checkLF 9 8 (fanL 8) (acceptL targets witnessesL hints 9)
      13 (search_3) = true := by
  exact checkLF_succ_of_kids (edge := (1, 3)) [4, 5, 6, 7, 8] (by decide +kernel)
    (List.forall_mem_cons.mpr ⟨search_3_4_checked,
      List.forall_mem_cons.mpr ⟨search_3_5_checked,
      List.forall_mem_cons.mpr ⟨search_3_6_checked,
      List.forall_mem_cons.mpr ⟨search_3_7_checked,
      List.forall_mem_cons.mpr ⟨search_3_8_checked,
      List.forall_mem_nil _⟩⟩⟩⟩⟩)

end Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree8
