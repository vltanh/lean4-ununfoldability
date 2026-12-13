module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree5.Witnesses

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree5

open TriangulationSearch

def search_8 : List Tri := sort3 8 1 2 :: (fanL 5)

def search_8_3 : List Tri := sort3 3 1 5 :: search_8

theorem search_8_3_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      12 (search_8_3) = true := by
  decide +kernel

def search_8_4 : List Tri := sort3 4 1 5 :: search_8

def search_8_4_8 : List Tri := sort3 8 1 4 :: search_8_4

theorem search_8_4_8_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      11 (search_8_4_8) = true := by
  decide +kernel

theorem search_8_4_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      12 (search_8_4) = true := by
  refine checkL_succ_of_children (edge := (1, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_4_8_checked

def search_8_6 : List Tri := sort3 6 1 5 :: search_8

def search_8_6_8 : List Tri := sort3 8 1 6 :: search_8_6

def search_8_6_8_4 : List Tri := sort3 4 2 3 :: search_8_6_8

theorem search_8_6_8_4_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      10 (search_8_6_8_4) = true := by
  decide +kernel

def search_8_6_8_6 : List Tri := sort3 6 2 3 :: search_8_6_8

theorem search_8_6_8_6_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      10 (search_8_6_8_6) = true := by
  decide +kernel

def search_8_6_8_7 : List Tri := sort3 7 2 3 :: search_8_6_8

theorem search_8_6_8_7_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      10 (search_8_6_8_7) = true := by
  decide +kernel

def search_8_6_8_8 : List Tri := sort3 8 2 3 :: search_8_6_8

def search_8_6_8_8_5 : List Tri := sort3 5 3 4 :: search_8_6_8_8

theorem search_8_6_8_8_5_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      9 (search_8_6_8_8_5) = true := by
  decide +kernel

def search_8_6_8_8_6 : List Tri := sort3 6 3 4 :: search_8_6_8_8

theorem search_8_6_8_8_6_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      9 (search_8_6_8_8_6) = true := by
  decide +kernel

def search_8_6_8_8_7 : List Tri := sort3 7 3 4 :: search_8_6_8_8

theorem search_8_6_8_8_7_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      9 (search_8_6_8_8_7) = true := by
  decide +kernel

def search_8_6_8_8_8 : List Tri := sort3 8 3 4 :: search_8_6_8_8

theorem search_8_6_8_8_8_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      9 (search_8_6_8_8_8) = true := by
  decide +kernel

theorem search_8_6_8_8_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      10 (search_8_6_8_8) = true := by
  refine checkL_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_6_8_8_5_checked
  · exact fun _ => search_8_6_8_8_6_checked
  · exact fun _ => search_8_6_8_8_7_checked
  · exact fun _ => search_8_6_8_8_8_checked

theorem search_8_6_8_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      11 (search_8_6_8) = true := by
  refine checkL_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_6_8_4_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_6_8_6_checked
  · exact fun _ => search_8_6_8_7_checked
  · exact fun _ => search_8_6_8_8_checked

theorem search_8_6_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      12 (search_8_6) = true := by
  refine checkL_succ_of_children (edge := (1, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_6_8_checked

def search_8_7 : List Tri := sort3 7 1 5 :: search_8

def search_8_7_8 : List Tri := sort3 8 1 7 :: search_8_7

def search_8_7_8_4 : List Tri := sort3 4 2 3 :: search_8_7_8

theorem search_8_7_8_4_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      10 (search_8_7_8_4) = true := by
  decide +kernel

def search_8_7_8_6 : List Tri := sort3 6 2 3 :: search_8_7_8

theorem search_8_7_8_6_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      10 (search_8_7_8_6) = true := by
  decide +kernel

def search_8_7_8_7 : List Tri := sort3 7 2 3 :: search_8_7_8

theorem search_8_7_8_7_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      10 (search_8_7_8_7) = true := by
  decide +kernel

def search_8_7_8_8 : List Tri := sort3 8 2 3 :: search_8_7_8

def search_8_7_8_8_5 : List Tri := sort3 5 3 4 :: search_8_7_8_8

theorem search_8_7_8_8_5_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      9 (search_8_7_8_8_5) = true := by
  decide +kernel

def search_8_7_8_8_6 : List Tri := sort3 6 3 4 :: search_8_7_8_8

theorem search_8_7_8_8_6_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      9 (search_8_7_8_8_6) = true := by
  decide +kernel

def search_8_7_8_8_7 : List Tri := sort3 7 3 4 :: search_8_7_8_8

theorem search_8_7_8_8_7_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      9 (search_8_7_8_8_7) = true := by
  decide +kernel

def search_8_7_8_8_8 : List Tri := sort3 8 3 4 :: search_8_7_8_8

theorem search_8_7_8_8_8_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      9 (search_8_7_8_8_8) = true := by
  decide +kernel

theorem search_8_7_8_8_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      10 (search_8_7_8_8) = true := by
  refine checkL_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_7_8_8_5_checked
  · exact fun _ => search_8_7_8_8_6_checked
  · exact fun _ => search_8_7_8_8_7_checked
  · exact fun _ => search_8_7_8_8_8_checked

theorem search_8_7_8_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      11 (search_8_7_8) = true := by
  refine checkL_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_7_8_4_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_7_8_6_checked
  · exact fun _ => search_8_7_8_7_checked
  · exact fun _ => search_8_7_8_8_checked

theorem search_8_7_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      12 (search_8_7) = true := by
  refine checkL_succ_of_children (edge := (1, 7)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_7_8_checked

def search_8_8 : List Tri := sort3 8 1 5 :: search_8

def search_8_8_4 : List Tri := sort3 4 2 3 :: search_8_8

theorem search_8_8_4_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      11 (search_8_8_4) = true := by
  decide +kernel

def search_8_8_6 : List Tri := sort3 6 2 3 :: search_8_8

def search_8_8_6_8 : List Tri := sort3 8 2 6 :: search_8_8_6

def search_8_8_6_8_5 : List Tri := sort3 5 3 4 :: search_8_8_6_8

theorem search_8_8_6_8_5_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      9 (search_8_8_6_8_5) = true := by
  decide +kernel

def search_8_8_6_8_6 : List Tri := sort3 6 3 4 :: search_8_8_6_8

theorem search_8_8_6_8_6_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      9 (search_8_8_6_8_6) = true := by
  decide +kernel

def search_8_8_6_8_7 : List Tri := sort3 7 3 4 :: search_8_8_6_8

theorem search_8_8_6_8_7_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      9 (search_8_8_6_8_7) = true := by
  decide +kernel

theorem search_8_8_6_8_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      10 (search_8_8_6_8) = true := by
  refine checkL_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_8_6_8_5_checked
  · exact fun _ => search_8_8_6_8_6_checked
  · exact fun _ => search_8_8_6_8_7_checked
  · exact fun h => absurd h (by decide +kernel)

theorem search_8_8_6_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      11 (search_8_8_6) = true := by
  refine checkL_succ_of_children (edge := (2, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_8_6_8_checked

def search_8_8_7 : List Tri := sort3 7 2 3 :: search_8_8

def search_8_8_7_8 : List Tri := sort3 8 2 7 :: search_8_8_7

def search_8_8_7_8_5 : List Tri := sort3 5 3 4 :: search_8_8_7_8

theorem search_8_8_7_8_5_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      9 (search_8_8_7_8_5) = true := by
  decide +kernel

def search_8_8_7_8_6 : List Tri := sort3 6 3 4 :: search_8_8_7_8

theorem search_8_8_7_8_6_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      9 (search_8_8_7_8_6) = true := by
  decide +kernel

def search_8_8_7_8_7 : List Tri := sort3 7 3 4 :: search_8_8_7_8

theorem search_8_8_7_8_7_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      9 (search_8_8_7_8_7) = true := by
  decide +kernel

theorem search_8_8_7_8_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      10 (search_8_8_7_8) = true := by
  refine checkL_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_8_7_8_5_checked
  · exact fun _ => search_8_8_7_8_6_checked
  · exact fun _ => search_8_8_7_8_7_checked
  · exact fun h => absurd h (by decide +kernel)

theorem search_8_8_7_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      11 (search_8_8_7) = true := by
  refine checkL_succ_of_children (edge := (2, 7)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_8_7_8_checked

def search_8_8_8 : List Tri := sort3 8 2 3 :: search_8_8

def search_8_8_8_5 : List Tri := sort3 5 3 4 :: search_8_8_8

theorem search_8_8_8_5_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      10 (search_8_8_8_5) = true := by
  decide +kernel

def search_8_8_8_6 : List Tri := sort3 6 3 4 :: search_8_8_8

theorem search_8_8_8_6_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      10 (search_8_8_8_6) = true := by
  decide +kernel

def search_8_8_8_7 : List Tri := sort3 7 3 4 :: search_8_8_8

theorem search_8_8_8_7_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      10 (search_8_8_8_7) = true := by
  decide +kernel

def search_8_8_8_8 : List Tri := sort3 8 3 4 :: search_8_8_8

theorem search_8_8_8_8_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      10 (search_8_8_8_8) = true := by
  decide +kernel

theorem search_8_8_8_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      11 (search_8_8_8) = true := by
  refine checkL_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_8_8_5_checked
  · exact fun _ => search_8_8_8_6_checked
  · exact fun _ => search_8_8_8_7_checked
  · exact fun _ => search_8_8_8_8_checked

theorem search_8_8_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      12 (search_8_8) = true := by
  refine checkL_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_8_4_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_8_6_checked
  · exact fun _ => search_8_8_7_checked
  · exact fun _ => search_8_8_8_checked

theorem search_8_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      13 (search_8) = true := by
  refine checkL_succ_of_children (edge := (1, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_3_checked
  · exact fun _ => search_8_4_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_6_checked
  · exact fun _ => search_8_7_checked
  · exact fun _ => search_8_8_checked

end Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree5
