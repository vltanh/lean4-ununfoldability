module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree8.Witnesses

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree8

open TriangulationSearch

def search_8 : List Tri := sort3 8 1 2 :: (fanL 8)

def search_8_4 : List Tri := sort3 4 2 3 :: search_8

theorem search_8_4_checked :
    checkLF 9 8 (fanL 8) (acceptL targets witnessesL hints 9)
      12 (search_8_4) = true := by
  decide +kernel

def search_8_5 : List Tri := sort3 5 2 3 :: search_8

theorem search_8_5_checked :
    checkLF 9 8 (fanL 8) (acceptL targets witnessesL hints 9)
      12 (search_8_5) = true := by
  decide +kernel

def search_8_6 : List Tri := sort3 6 2 3 :: search_8

def search_8_6_4 : List Tri := sort3 4 2 6 :: search_8_6

theorem search_8_6_4_checked :
    checkLF 9 8 (fanL 8) (acceptL targets witnessesL hints 9)
      11 (search_8_6_4) = true := by
  decide +kernel

def search_8_6_5 : List Tri := sort3 5 2 6 :: search_8_6

theorem search_8_6_5_checked :
    checkLF 9 8 (fanL 8) (acceptL targets witnessesL hints 9)
      11 (search_8_6_5) = true := by
  decide +kernel

def search_8_6_7 : List Tri := sort3 7 2 6 :: search_8_6

theorem search_8_6_7_checked :
    checkLF 9 8 (fanL 8) (acceptL targets witnessesL hints 9)
      11 (search_8_6_7) = true := by
  decide +kernel

def search_8_6_8 : List Tri := sort3 8 2 6 :: search_8_6

theorem search_8_6_8_checked :
    checkLF 9 8 (fanL 8) (acceptL targets witnessesL hints 9)
      11 (search_8_6_8) = true := by
  decide +kernel

theorem search_8_6_checked :
    checkLF 9 8 (fanL 8) (acceptL targets witnessesL hints 9)
      12 (search_8_6) = true := by
  exact checkLF_succ_of_kids (edge := (2, 6)) [4, 5, 7, 8] (by decide +kernel)
    (List.forall_mem_cons.mpr ⟨search_8_6_4_checked,
      List.forall_mem_cons.mpr ⟨search_8_6_5_checked,
      List.forall_mem_cons.mpr ⟨search_8_6_7_checked,
      List.forall_mem_cons.mpr ⟨search_8_6_8_checked,
      List.forall_mem_nil _⟩⟩⟩⟩)

def search_8_7 : List Tri := sort3 7 2 3 :: search_8

def search_8_7_4 : List Tri := sort3 4 2 7 :: search_8_7

theorem search_8_7_4_checked :
    checkLF 9 8 (fanL 8) (acceptL targets witnessesL hints 9)
      11 (search_8_7_4) = true := by
  decide +kernel

def search_8_7_5 : List Tri := sort3 5 2 7 :: search_8_7

theorem search_8_7_5_checked :
    checkLF 9 8 (fanL 8) (acceptL targets witnessesL hints 9)
      11 (search_8_7_5) = true := by
  decide +kernel

def search_8_7_6 : List Tri := sort3 6 2 7 :: search_8_7

theorem search_8_7_6_checked :
    checkLF 9 8 (fanL 8) (acceptL targets witnessesL hints 9)
      11 (search_8_7_6) = true := by
  decide +kernel

def search_8_7_8 : List Tri := sort3 8 2 7 :: search_8_7

theorem search_8_7_8_checked :
    checkLF 9 8 (fanL 8) (acceptL targets witnessesL hints 9)
      11 (search_8_7_8) = true := by
  decide +kernel

theorem search_8_7_checked :
    checkLF 9 8 (fanL 8) (acceptL targets witnessesL hints 9)
      12 (search_8_7) = true := by
  exact checkLF_succ_of_kids (edge := (2, 7)) [4, 5, 6, 8] (by decide +kernel)
    (List.forall_mem_cons.mpr ⟨search_8_7_4_checked,
      List.forall_mem_cons.mpr ⟨search_8_7_5_checked,
      List.forall_mem_cons.mpr ⟨search_8_7_6_checked,
      List.forall_mem_cons.mpr ⟨search_8_7_8_checked,
      List.forall_mem_nil _⟩⟩⟩⟩)

def search_8_8 : List Tri := sort3 8 2 3 :: search_8

def search_8_8_1 : List Tri := sort3 1 3 4 :: search_8_8

theorem search_8_8_1_checked :
    checkLF 9 8 (fanL 8) (acceptL targets witnessesL hints 9)
      11 (search_8_8_1) = true := by
  decide +kernel

def search_8_8_5 : List Tri := sort3 5 3 4 :: search_8_8

theorem search_8_8_5_checked :
    checkLF 9 8 (fanL 8) (acceptL targets witnessesL hints 9)
      11 (search_8_8_5) = true := by
  decide +kernel

def search_8_8_6 : List Tri := sort3 6 3 4 :: search_8_8

theorem search_8_8_6_checked :
    checkLF 9 8 (fanL 8) (acceptL targets witnessesL hints 9)
      11 (search_8_8_6) = true := by
  decide +kernel

def search_8_8_7 : List Tri := sort3 7 3 4 :: search_8_8

theorem search_8_8_7_checked :
    checkLF 9 8 (fanL 8) (acceptL targets witnessesL hints 9)
      11 (search_8_8_7) = true := by
  decide +kernel

def search_8_8_8 : List Tri := sort3 8 3 4 :: search_8_8

theorem search_8_8_8_checked :
    checkLF 9 8 (fanL 8) (acceptL targets witnessesL hints 9)
      11 (search_8_8_8) = true := by
  decide +kernel

theorem search_8_8_checked :
    checkLF 9 8 (fanL 8) (acceptL targets witnessesL hints 9)
      12 (search_8_8) = true := by
  exact checkLF_succ_of_kids (edge := (3, 4)) [1, 5, 6, 7, 8] (by decide +kernel)
    (List.forall_mem_cons.mpr ⟨search_8_8_1_checked,
      List.forall_mem_cons.mpr ⟨search_8_8_5_checked,
      List.forall_mem_cons.mpr ⟨search_8_8_6_checked,
      List.forall_mem_cons.mpr ⟨search_8_8_7_checked,
      List.forall_mem_cons.mpr ⟨search_8_8_8_checked,
      List.forall_mem_nil _⟩⟩⟩⟩⟩)

theorem search_8_checked :
    checkLF 9 8 (fanL 8) (acceptL targets witnessesL hints 9)
      13 (search_8) = true := by
  exact checkLF_succ_of_kids (edge := (2, 3)) [4, 5, 6, 7, 8] (by decide +kernel)
    (List.forall_mem_cons.mpr ⟨search_8_4_checked,
      List.forall_mem_cons.mpr ⟨search_8_5_checked,
      List.forall_mem_cons.mpr ⟨search_8_6_checked,
      List.forall_mem_cons.mpr ⟨search_8_7_checked,
      List.forall_mem_cons.mpr ⟨search_8_8_checked,
      List.forall_mem_nil _⟩⟩⟩⟩⟩)

end Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree8
