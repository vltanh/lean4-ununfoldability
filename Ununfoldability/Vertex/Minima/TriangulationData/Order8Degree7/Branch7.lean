module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree7.Witnesses

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree7

open TriangulationSearch

def search_7 : List Tri := sort3 7 1 2 :: (fanL 7)

def search_7_4 : List Tri := sort3 4 2 3 :: search_7

def search_7_4_5 : List Tri := sort3 5 2 4 :: search_7_4

theorem search_7_4_5_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      9 (search_7_4_5) = true := by
  decide +kernel

def search_7_4_6 : List Tri := sort3 6 2 4 :: search_7_4

theorem search_7_4_6_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      9 (search_7_4_6) = true := by
  decide +kernel

def search_7_4_7 : List Tri := sort3 7 2 4 :: search_7_4

theorem search_7_4_7_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      9 (search_7_4_7) = true := by
  decide +kernel

theorem search_7_4_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      10 (search_7_4) = true := by
  refine checkL_succ_of_children (edge := (2, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_7_4_5_checked
  · exact fun _ => search_7_4_6_checked
  · exact fun _ => search_7_4_7_checked

def search_7_5 : List Tri := sort3 5 2 3 :: search_7

def search_7_5_4 : List Tri := sort3 4 2 5 :: search_7_5

theorem search_7_5_4_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      9 (search_7_5_4) = true := by
  decide +kernel

def search_7_5_6 : List Tri := sort3 6 2 5 :: search_7_5

theorem search_7_5_6_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      9 (search_7_5_6) = true := by
  decide +kernel

def search_7_5_7 : List Tri := sort3 7 2 5 :: search_7_5

def search_7_5_7_1 : List Tri := sort3 1 3 4 :: search_7_5_7

theorem search_7_5_7_1_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      8 (search_7_5_7_1) = true := by
  decide +kernel

def search_7_5_7_5 : List Tri := sort3 5 3 4 :: search_7_5_7

theorem search_7_5_7_5_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      8 (search_7_5_7_5) = true := by
  decide +kernel

def search_7_5_7_6 : List Tri := sort3 6 3 4 :: search_7_5_7

theorem search_7_5_7_6_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      8 (search_7_5_7_6) = true := by
  decide +kernel

def search_7_5_7_7 : List Tri := sort3 7 3 4 :: search_7_5_7

theorem search_7_5_7_7_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      8 (search_7_5_7_7) = true := by
  decide +kernel

theorem search_7_5_7_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      9 (search_7_5_7) = true := by
  refine checkL_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_7_5_7_1_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_7_5_7_5_checked
  · exact fun _ => search_7_5_7_6_checked
  · exact fun _ => search_7_5_7_7_checked

theorem search_7_5_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      10 (search_7_5) = true := by
  refine checkL_succ_of_children (edge := (2, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_7_5_4_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_7_5_6_checked
  · exact fun _ => search_7_5_7_checked

def search_7_6 : List Tri := sort3 6 2 3 :: search_7

def search_7_6_4 : List Tri := sort3 4 2 6 :: search_7_6

theorem search_7_6_4_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      9 (search_7_6_4) = true := by
  decide +kernel

def search_7_6_5 : List Tri := sort3 5 2 6 :: search_7_6

theorem search_7_6_5_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      9 (search_7_6_5) = true := by
  decide +kernel

def search_7_6_7 : List Tri := sort3 7 2 6 :: search_7_6

def search_7_6_7_1 : List Tri := sort3 1 3 4 :: search_7_6_7

theorem search_7_6_7_1_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      8 (search_7_6_7_1) = true := by
  decide +kernel

def search_7_6_7_5 : List Tri := sort3 5 3 4 :: search_7_6_7

theorem search_7_6_7_5_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      8 (search_7_6_7_5) = true := by
  decide +kernel

def search_7_6_7_6 : List Tri := sort3 6 3 4 :: search_7_6_7

theorem search_7_6_7_6_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      8 (search_7_6_7_6) = true := by
  decide +kernel

def search_7_6_7_7 : List Tri := sort3 7 3 4 :: search_7_6_7

theorem search_7_6_7_7_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      8 (search_7_6_7_7) = true := by
  decide +kernel

theorem search_7_6_7_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      9 (search_7_6_7) = true := by
  refine checkL_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_7_6_7_1_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_7_6_7_5_checked
  · exact fun _ => search_7_6_7_6_checked
  · exact fun _ => search_7_6_7_7_checked

theorem search_7_6_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      10 (search_7_6) = true := by
  refine checkL_succ_of_children (edge := (2, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_7_6_4_checked
  · exact fun _ => search_7_6_5_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_7_6_7_checked

def search_7_7 : List Tri := sort3 7 2 3 :: search_7

def search_7_7_1 : List Tri := sort3 1 3 4 :: search_7_7

theorem search_7_7_1_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      9 (search_7_7_1) = true := by
  decide +kernel

def search_7_7_5 : List Tri := sort3 5 3 4 :: search_7_7

theorem search_7_7_5_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      9 (search_7_7_5) = true := by
  decide +kernel

def search_7_7_6 : List Tri := sort3 6 3 4 :: search_7_7

theorem search_7_7_6_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      9 (search_7_7_6) = true := by
  decide +kernel

def search_7_7_7 : List Tri := sort3 7 3 4 :: search_7_7

def search_7_7_7_1 : List Tri := sort3 1 4 5 :: search_7_7_7

theorem search_7_7_7_1_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      8 (search_7_7_7_1) = true := by
  decide +kernel

def search_7_7_7_2 : List Tri := sort3 2 4 5 :: search_7_7_7

theorem search_7_7_7_2_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      8 (search_7_7_7_2) = true := by
  decide +kernel

def search_7_7_7_6 : List Tri := sort3 6 4 5 :: search_7_7_7

theorem search_7_7_7_6_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      8 (search_7_7_7_6) = true := by
  decide +kernel

def search_7_7_7_7 : List Tri := sort3 7 4 5 :: search_7_7_7

theorem search_7_7_7_7_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      8 (search_7_7_7_7) = true := by
  decide +kernel

theorem search_7_7_7_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      9 (search_7_7_7) = true := by
  refine checkL_succ_of_children (edge := (4, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_7_7_7_1_checked
  · exact fun _ => search_7_7_7_2_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_7_7_7_6_checked
  · exact fun _ => search_7_7_7_7_checked

theorem search_7_7_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      10 (search_7_7) = true := by
  refine checkL_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_7_7_1_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_7_7_5_checked
  · exact fun _ => search_7_7_6_checked
  · exact fun _ => search_7_7_7_checked

theorem search_7_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      11 (search_7) = true := by
  refine checkL_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_7_4_checked
  · exact fun _ => search_7_5_checked
  · exact fun _ => search_7_6_checked
  · exact fun _ => search_7_7_checked

end Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree7
