module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree6.Witnesses

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree6

open TriangulationSearch

def search_3 : List Tri := sort3 3 1 2 :: (fanL 6)

def search_3_4 : List Tri := sort3 4 1 3 :: search_3

def search_3_4_5 : List Tri := sort3 5 1 4 :: search_3_4

theorem search_3_4_5_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      9 (search_3_4_5) = true := by
  decide +kernel

def search_3_4_6 : List Tri := sort3 6 1 4 :: search_3_4

theorem search_3_4_6_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      9 (search_3_4_6) = true := by
  decide +kernel

def search_3_4_7 : List Tri := sort3 7 1 4 :: search_3_4

theorem search_3_4_7_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      9 (search_3_4_7) = true := by
  decide +kernel

theorem search_3_4_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      10 (search_3_4) = true := by
  refine checkL_succ_of_children (edge := (1, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_3_4_5_checked
  · exact fun _ => search_3_4_6_checked
  · exact fun _ => search_3_4_7_checked

def search_3_5 : List Tri := sort3 5 1 3 :: search_3

def search_3_5_4 : List Tri := sort3 4 1 5 :: search_3_5

theorem search_3_5_4_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      9 (search_3_5_4) = true := by
  decide +kernel

def search_3_5_6 : List Tri := sort3 6 1 5 :: search_3_5

theorem search_3_5_6_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      9 (search_3_5_6) = true := by
  decide +kernel

def search_3_5_7 : List Tri := sort3 7 1 5 :: search_3_5

theorem search_3_5_7_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      9 (search_3_5_7) = true := by
  decide +kernel

theorem search_3_5_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      10 (search_3_5) = true := by
  refine checkL_succ_of_children (edge := (1, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_3_5_4_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_3_5_6_checked
  · exact fun _ => search_3_5_7_checked

def search_3_6 : List Tri := sort3 6 1 3 :: search_3

def search_3_6_5 : List Tri := sort3 5 3 4 :: search_3_6

theorem search_3_6_5_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      9 (search_3_6_5) = true := by
  decide +kernel

def search_3_6_6 : List Tri := sort3 6 3 4 :: search_3_6

def search_3_6_6_1 : List Tri := sort3 1 4 5 :: search_3_6_6

theorem search_3_6_6_1_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      8 (search_3_6_6_1) = true := by
  decide +kernel

def search_3_6_6_2 : List Tri := sort3 2 4 5 :: search_3_6_6

theorem search_3_6_6_2_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      8 (search_3_6_6_2) = true := by
  decide +kernel

def search_3_6_6_6 : List Tri := sort3 6 4 5 :: search_3_6_6

theorem search_3_6_6_6_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      8 (search_3_6_6_6) = true := by
  decide +kernel

def search_3_6_6_7 : List Tri := sort3 7 4 5 :: search_3_6_6

theorem search_3_6_6_7_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      8 (search_3_6_6_7) = true := by
  decide +kernel

theorem search_3_6_6_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      9 (search_3_6_6) = true := by
  refine checkL_succ_of_children (edge := (4, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_3_6_6_1_checked
  · exact fun _ => search_3_6_6_2_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_3_6_6_6_checked
  · exact fun _ => search_3_6_6_7_checked

def search_3_6_7 : List Tri := sort3 7 3 4 :: search_3_6

theorem search_3_6_7_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      9 (search_3_6_7) = true := by
  decide +kernel

theorem search_3_6_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      10 (search_3_6) = true := by
  refine checkL_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_3_6_5_checked
  · exact fun _ => search_3_6_6_checked
  · exact fun _ => search_3_6_7_checked

def search_3_7 : List Tri := sort3 7 1 3 :: search_3

def search_3_7_4 : List Tri := sort3 4 1 6 :: search_3_7

theorem search_3_7_4_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      9 (search_3_7_4) = true := by
  decide +kernel

def search_3_7_5 : List Tri := sort3 5 1 6 :: search_3_7

theorem search_3_7_5_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      9 (search_3_7_5) = true := by
  decide +kernel

def search_3_7_7 : List Tri := sort3 7 1 6 :: search_3_7

def search_3_7_7_5 : List Tri := sort3 5 3 4 :: search_3_7_7

theorem search_3_7_7_5_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      8 (search_3_7_7_5) = true := by
  decide +kernel

def search_3_7_7_6 : List Tri := sort3 6 3 4 :: search_3_7_7

theorem search_3_7_7_6_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      8 (search_3_7_7_6) = true := by
  decide +kernel

def search_3_7_7_7 : List Tri := sort3 7 3 4 :: search_3_7_7

theorem search_3_7_7_7_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      8 (search_3_7_7_7) = true := by
  decide +kernel

theorem search_3_7_7_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      9 (search_3_7_7) = true := by
  refine checkL_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_3_7_7_5_checked
  · exact fun _ => search_3_7_7_6_checked
  · exact fun _ => search_3_7_7_7_checked

theorem search_3_7_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      10 (search_3_7) = true := by
  refine checkL_succ_of_children (edge := (1, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_3_7_4_checked
  · exact fun _ => search_3_7_5_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_3_7_7_checked

theorem search_3_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      11 (search_3) = true := by
  refine checkL_succ_of_children (edge := (1, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_3_4_checked
  · exact fun _ => search_3_5_checked
  · exact fun _ => search_3_6_checked
  · exact fun _ => search_3_7_checked

end Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree6
