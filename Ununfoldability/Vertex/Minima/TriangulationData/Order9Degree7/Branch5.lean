module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree7.Witnesses

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree7

open TriangulationSearch

def search_5 : List Tri := sort3 5 1 2 :: (fanL 7)

def search_5_3 : List Tri := sort3 3 1 5 :: search_5

def search_5_3_4 : List Tri := sort3 4 1 3 :: search_5_3

theorem search_5_3_4_checked :
    checkLF 9 7 (fanL 7) (acceptL targets witnessesL hints 9)
      11 (search_5_3_4) = true := by
  decide +kernel

def search_5_3_6 : List Tri := sort3 6 1 3 :: search_5_3

theorem search_5_3_6_checked :
    checkLF 9 7 (fanL 7) (acceptL targets witnessesL hints 9)
      11 (search_5_3_6) = true := by
  decide +kernel

def search_5_3_7 : List Tri := sort3 7 1 3 :: search_5_3

theorem search_5_3_7_checked :
    checkLF 9 7 (fanL 7) (acceptL targets witnessesL hints 9)
      11 (search_5_3_7) = true := by
  decide +kernel

def search_5_3_8 : List Tri := sort3 8 1 3 :: search_5_3

theorem search_5_3_8_checked :
    checkLF 9 7 (fanL 7) (acceptL targets witnessesL hints 9)
      11 (search_5_3_8) = true := by
  decide +kernel

theorem search_5_3_checked :
    checkLF 9 7 (fanL 7) (acceptL targets witnessesL hints 9)
      12 (search_5_3) = true := by
  exact checkLF_succ_of_kids (edge := (1, 3)) [4, 6, 7, 8] (by decide +kernel)
    (List.forall_mem_cons.mpr ⟨search_5_3_4_checked,
      List.forall_mem_cons.mpr ⟨search_5_3_6_checked,
      List.forall_mem_cons.mpr ⟨search_5_3_7_checked,
      List.forall_mem_cons.mpr ⟨search_5_3_8_checked,
      List.forall_mem_nil _⟩⟩⟩⟩)

def search_5_4 : List Tri := sort3 4 1 5 :: search_5

def search_5_4_3 : List Tri := sort3 3 1 4 :: search_5_4

theorem search_5_4_3_checked :
    checkLF 9 7 (fanL 7) (acceptL targets witnessesL hints 9)
      11 (search_5_4_3) = true := by
  decide +kernel

def search_5_4_6 : List Tri := sort3 6 1 4 :: search_5_4

theorem search_5_4_6_checked :
    checkLF 9 7 (fanL 7) (acceptL targets witnessesL hints 9)
      11 (search_5_4_6) = true := by
  decide +kernel

def search_5_4_7 : List Tri := sort3 7 1 4 :: search_5_4

theorem search_5_4_7_checked :
    checkLF 9 7 (fanL 7) (acceptL targets witnessesL hints 9)
      11 (search_5_4_7) = true := by
  decide +kernel

def search_5_4_8 : List Tri := sort3 8 1 4 :: search_5_4

theorem search_5_4_8_checked :
    checkLF 9 7 (fanL 7) (acceptL targets witnessesL hints 9)
      11 (search_5_4_8) = true := by
  decide +kernel

theorem search_5_4_checked :
    checkLF 9 7 (fanL 7) (acceptL targets witnessesL hints 9)
      12 (search_5_4) = true := by
  exact checkLF_succ_of_kids (edge := (1, 4)) [3, 6, 7, 8] (by decide +kernel)
    (List.forall_mem_cons.mpr ⟨search_5_4_3_checked,
      List.forall_mem_cons.mpr ⟨search_5_4_6_checked,
      List.forall_mem_cons.mpr ⟨search_5_4_7_checked,
      List.forall_mem_cons.mpr ⟨search_5_4_8_checked,
      List.forall_mem_nil _⟩⟩⟩⟩)

def search_5_6 : List Tri := sort3 6 1 5 :: search_5

def search_5_6_3 : List Tri := sort3 3 1 6 :: search_5_6

theorem search_5_6_3_checked :
    checkLF 9 7 (fanL 7) (acceptL targets witnessesL hints 9)
      11 (search_5_6_3) = true := by
  decide +kernel

def search_5_6_4 : List Tri := sort3 4 1 6 :: search_5_6

theorem search_5_6_4_checked :
    checkLF 9 7 (fanL 7) (acceptL targets witnessesL hints 9)
      11 (search_5_6_4) = true := by
  decide +kernel

def search_5_6_7 : List Tri := sort3 7 1 6 :: search_5_6

theorem search_5_6_7_checked :
    checkLF 9 7 (fanL 7) (acceptL targets witnessesL hints 9)
      11 (search_5_6_7) = true := by
  decide +kernel

def search_5_6_8 : List Tri := sort3 8 1 6 :: search_5_6

theorem search_5_6_8_checked :
    checkLF 9 7 (fanL 7) (acceptL targets witnessesL hints 9)
      11 (search_5_6_8) = true := by
  decide +kernel

theorem search_5_6_checked :
    checkLF 9 7 (fanL 7) (acceptL targets witnessesL hints 9)
      12 (search_5_6) = true := by
  exact checkLF_succ_of_kids (edge := (1, 6)) [3, 4, 7, 8] (by decide +kernel)
    (List.forall_mem_cons.mpr ⟨search_5_6_3_checked,
      List.forall_mem_cons.mpr ⟨search_5_6_4_checked,
      List.forall_mem_cons.mpr ⟨search_5_6_7_checked,
      List.forall_mem_cons.mpr ⟨search_5_6_8_checked,
      List.forall_mem_nil _⟩⟩⟩⟩)

def search_5_7 : List Tri := sort3 7 1 5 :: search_5

def search_5_7_4 : List Tri := sort3 4 2 3 :: search_5_7

theorem search_5_7_4_checked :
    checkLF 9 7 (fanL 7) (acceptL targets witnessesL hints 9)
      11 (search_5_7_4) = true := by
  decide +kernel

def search_5_7_5 : List Tri := sort3 5 2 3 :: search_5_7

theorem search_5_7_5_checked :
    checkLF 9 7 (fanL 7) (acceptL targets witnessesL hints 9)
      11 (search_5_7_5) = true := by
  decide +kernel

def search_5_7_6 : List Tri := sort3 6 2 3 :: search_5_7

theorem search_5_7_6_checked :
    checkLF 9 7 (fanL 7) (acceptL targets witnessesL hints 9)
      11 (search_5_7_6) = true := by
  decide +kernel

def search_5_7_7 : List Tri := sort3 7 2 3 :: search_5_7

theorem search_5_7_7_checked :
    checkLF 9 7 (fanL 7) (acceptL targets witnessesL hints 9)
      11 (search_5_7_7) = true := by
  decide +kernel

def search_5_7_8 : List Tri := sort3 8 2 3 :: search_5_7

theorem search_5_7_8_checked :
    checkLF 9 7 (fanL 7) (acceptL targets witnessesL hints 9)
      11 (search_5_7_8) = true := by
  decide +kernel

theorem search_5_7_checked :
    checkLF 9 7 (fanL 7) (acceptL targets witnessesL hints 9)
      12 (search_5_7) = true := by
  exact checkLF_succ_of_kids (edge := (2, 3)) [4, 5, 6, 7, 8] (by decide +kernel)
    (List.forall_mem_cons.mpr ⟨search_5_7_4_checked,
      List.forall_mem_cons.mpr ⟨search_5_7_5_checked,
      List.forall_mem_cons.mpr ⟨search_5_7_6_checked,
      List.forall_mem_cons.mpr ⟨search_5_7_7_checked,
      List.forall_mem_cons.mpr ⟨search_5_7_8_checked,
      List.forall_mem_nil _⟩⟩⟩⟩⟩)

def search_5_8 : List Tri := sort3 8 1 5 :: search_5

def search_5_8_3 : List Tri := sort3 3 1 7 :: search_5_8

theorem search_5_8_3_checked :
    checkLF 9 7 (fanL 7) (acceptL targets witnessesL hints 9)
      11 (search_5_8_3) = true := by
  decide +kernel

def search_5_8_4 : List Tri := sort3 4 1 7 :: search_5_8

theorem search_5_8_4_checked :
    checkLF 9 7 (fanL 7) (acceptL targets witnessesL hints 9)
      11 (search_5_8_4) = true := by
  decide +kernel

def search_5_8_6 : List Tri := sort3 6 1 7 :: search_5_8

theorem search_5_8_6_checked :
    checkLF 9 7 (fanL 7) (acceptL targets witnessesL hints 9)
      11 (search_5_8_6) = true := by
  decide +kernel

def search_5_8_8 : List Tri := sort3 8 1 7 :: search_5_8

def search_5_8_8_4 : List Tri := sort3 4 2 3 :: search_5_8_8

theorem search_5_8_8_4_checked :
    checkLF 9 7 (fanL 7) (acceptL targets witnessesL hints 9)
      10 (search_5_8_8_4) = true := by
  decide +kernel

def search_5_8_8_5 : List Tri := sort3 5 2 3 :: search_5_8_8

theorem search_5_8_8_5_checked :
    checkLF 9 7 (fanL 7) (acceptL targets witnessesL hints 9)
      10 (search_5_8_8_5) = true := by
  decide +kernel

def search_5_8_8_6 : List Tri := sort3 6 2 3 :: search_5_8_8

theorem search_5_8_8_6_checked :
    checkLF 9 7 (fanL 7) (acceptL targets witnessesL hints 9)
      10 (search_5_8_8_6) = true := by
  decide +kernel

def search_5_8_8_7 : List Tri := sort3 7 2 3 :: search_5_8_8

theorem search_5_8_8_7_checked :
    checkLF 9 7 (fanL 7) (acceptL targets witnessesL hints 9)
      10 (search_5_8_8_7) = true := by
  decide +kernel

def search_5_8_8_8 : List Tri := sort3 8 2 3 :: search_5_8_8

theorem search_5_8_8_8_checked :
    checkLF 9 7 (fanL 7) (acceptL targets witnessesL hints 9)
      10 (search_5_8_8_8) = true := by
  decide +kernel

theorem search_5_8_8_checked :
    checkLF 9 7 (fanL 7) (acceptL targets witnessesL hints 9)
      11 (search_5_8_8) = true := by
  exact checkLF_succ_of_kids (edge := (2, 3)) [4, 5, 6, 7, 8] (by decide +kernel)
    (List.forall_mem_cons.mpr ⟨search_5_8_8_4_checked,
      List.forall_mem_cons.mpr ⟨search_5_8_8_5_checked,
      List.forall_mem_cons.mpr ⟨search_5_8_8_6_checked,
      List.forall_mem_cons.mpr ⟨search_5_8_8_7_checked,
      List.forall_mem_cons.mpr ⟨search_5_8_8_8_checked,
      List.forall_mem_nil _⟩⟩⟩⟩⟩)

theorem search_5_8_checked :
    checkLF 9 7 (fanL 7) (acceptL targets witnessesL hints 9)
      12 (search_5_8) = true := by
  exact checkLF_succ_of_kids (edge := (1, 7)) [3, 4, 6, 8] (by decide +kernel)
    (List.forall_mem_cons.mpr ⟨search_5_8_3_checked,
      List.forall_mem_cons.mpr ⟨search_5_8_4_checked,
      List.forall_mem_cons.mpr ⟨search_5_8_6_checked,
      List.forall_mem_cons.mpr ⟨search_5_8_8_checked,
      List.forall_mem_nil _⟩⟩⟩⟩)

theorem search_5_checked :
    checkLF 9 7 (fanL 7) (acceptL targets witnessesL hints 9)
      13 (search_5) = true := by
  exact checkLF_succ_of_kids (edge := (1, 5)) [3, 4, 6, 7, 8] (by decide +kernel)
    (List.forall_mem_cons.mpr ⟨search_5_3_checked,
      List.forall_mem_cons.mpr ⟨search_5_4_checked,
      List.forall_mem_cons.mpr ⟨search_5_6_checked,
      List.forall_mem_cons.mpr ⟨search_5_7_checked,
      List.forall_mem_cons.mpr ⟨search_5_8_checked,
      List.forall_mem_nil _⟩⟩⟩⟩⟩)

end Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree7
