module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree6.Witnesses

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree6

open TriangulationSearch

def search_6 : List Tri := sort3 6 1 2 :: (fanL 6)

def search_6_4 : List Tri := sort3 4 2 3 :: search_6

def search_6_4_5 : List Tri := sort3 5 2 4 :: search_6_4

theorem search_6_4_5_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      9 (search_6_4_5) = true := by
  decide +kernel

def search_6_4_6 : List Tri := sort3 6 2 4 :: search_6_4

theorem search_6_4_6_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      9 (search_6_4_6) = true := by
  decide +kernel

def search_6_4_7 : List Tri := sort3 7 2 4 :: search_6_4

theorem search_6_4_7_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      9 (search_6_4_7) = true := by
  decide +kernel

theorem search_6_4_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      10 (search_6_4) = true := by
  refine checkL_succ_of_children (edge := (2, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_4_5_checked
  · exact fun _ => search_6_4_6_checked
  · exact fun _ => search_6_4_7_checked

def search_6_5 : List Tri := sort3 5 2 3 :: search_6

def search_6_5_4 : List Tri := sort3 4 2 5 :: search_6_5

def search_6_5_4_6 : List Tri := sort3 6 2 4 :: search_6_5_4

theorem search_6_5_4_6_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      8 (search_6_5_4_6) = true := by
  decide +kernel

theorem search_6_5_4_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      9 (search_6_5_4) = true := by
  refine checkL_succ_of_children (edge := (2, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_5_4_6_checked
  · exact fun h => absurd h (by decide +kernel)

def search_6_5_6 : List Tri := sort3 6 2 5 :: search_6_5

def search_6_5_6_1 : List Tri := sort3 1 3 4 :: search_6_5_6

theorem search_6_5_6_1_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      8 (search_6_5_6_1) = true := by
  decide +kernel

def search_6_5_6_5 : List Tri := sort3 5 3 4 :: search_6_5_6

theorem search_6_5_6_5_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      8 (search_6_5_6_5) = true := by
  decide +kernel

def search_6_5_6_6 : List Tri := sort3 6 3 4 :: search_6_5_6

theorem search_6_5_6_6_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      8 (search_6_5_6_6) = true := by
  decide +kernel

def search_6_5_6_7 : List Tri := sort3 7 3 4 :: search_6_5_6

theorem search_6_5_6_7_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      8 (search_6_5_6_7) = true := by
  decide +kernel

theorem search_6_5_6_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      9 (search_6_5_6) = true := by
  refine checkL_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_5_6_1_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_5_6_5_checked
  · exact fun _ => search_6_5_6_6_checked
  · exact fun _ => search_6_5_6_7_checked

def search_6_5_7 : List Tri := sort3 7 2 5 :: search_6_5

theorem search_6_5_7_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      9 (search_6_5_7) = true := by
  decide +kernel

theorem search_6_5_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      10 (search_6_5) = true := by
  refine checkL_succ_of_children (edge := (2, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_5_4_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_5_6_checked
  · exact fun _ => search_6_5_7_checked

def search_6_6 : List Tri := sort3 6 2 3 :: search_6

def search_6_6_1 : List Tri := sort3 1 3 4 :: search_6_6

theorem search_6_6_1_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      9 (search_6_6_1) = true := by
  decide +kernel

def search_6_6_5 : List Tri := sort3 5 3 4 :: search_6_6

theorem search_6_6_5_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      9 (search_6_6_5) = true := by
  decide +kernel

def search_6_6_6 : List Tri := sort3 6 3 4 :: search_6_6

theorem search_6_6_6_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      9 (search_6_6_6) = true := by
  decide +kernel

def search_6_6_7 : List Tri := sort3 7 3 4 :: search_6_6

theorem search_6_6_7_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      9 (search_6_6_7) = true := by
  decide +kernel

theorem search_6_6_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      10 (search_6_6) = true := by
  refine checkL_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_6_1_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_6_5_checked
  · exact fun _ => search_6_6_6_checked
  · exact fun _ => search_6_6_7_checked

def search_6_7 : List Tri := sort3 7 2 3 :: search_6

def search_6_7_4 : List Tri := sort3 4 2 6 :: search_6_7

theorem search_6_7_4_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      9 (search_6_7_4) = true := by
  decide +kernel

def search_6_7_5 : List Tri := sort3 5 2 6 :: search_6_7

theorem search_6_7_5_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      9 (search_6_7_5) = true := by
  decide +kernel

def search_6_7_7 : List Tri := sort3 7 2 6 :: search_6_7

def search_6_7_7_1 : List Tri := sort3 1 3 4 :: search_6_7_7

theorem search_6_7_7_1_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      8 (search_6_7_7_1) = true := by
  decide +kernel

def search_6_7_7_5 : List Tri := sort3 5 3 4 :: search_6_7_7

theorem search_6_7_7_5_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      8 (search_6_7_7_5) = true := by
  decide +kernel

def search_6_7_7_7 : List Tri := sort3 7 3 4 :: search_6_7_7

theorem search_6_7_7_7_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      8 (search_6_7_7_7) = true := by
  decide +kernel

theorem search_6_7_7_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      9 (search_6_7_7) = true := by
  refine checkL_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_7_7_1_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_7_7_5_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_7_7_7_checked

theorem search_6_7_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      10 (search_6_7) = true := by
  refine checkL_succ_of_children (edge := (2, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_7_4_checked
  · exact fun _ => search_6_7_5_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_7_7_checked

theorem search_6_checked :
    checkL 8 6 (fanL 6) (acceptL targets witnesses hints 8)
      11 (search_6) = true := by
  refine checkL_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_4_checked
  · exact fun _ => search_6_5_checked
  · exact fun _ => search_6_6_checked
  · exact fun _ => search_6_7_checked

end Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree6
