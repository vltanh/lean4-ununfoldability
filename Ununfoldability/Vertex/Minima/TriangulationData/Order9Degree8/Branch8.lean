module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree8.Witnesses

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree8

open TriangulationSearch

def search_8 : List Tri := sort3 8 1 2 :: (fanL 8)

def search_8_4 : List Tri := sort3 4 2 3 :: search_8

def search_8_4_5 : List Tri := sort3 5 2 4 :: search_8_4

def search_8_4_5_6 : List Tri := sort3 6 2 5 :: search_8_4_5

theorem search_8_4_5_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_4_5_6) = true := by
  decide +kernel

def search_8_4_5_7 : List Tri := sort3 7 2 5 :: search_8_4_5

theorem search_8_4_5_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_4_5_7) = true := by
  decide +kernel

def search_8_4_5_8 : List Tri := sort3 8 2 5 :: search_8_4_5

def search_8_4_5_8_1 : List Tri := sort3 1 5 6 :: search_8_4_5_8

theorem search_8_4_5_8_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_4_5_8_1) = true := by
  decide +kernel

def search_8_4_5_8_3 : List Tri := sort3 3 5 6 :: search_8_4_5_8

theorem search_8_4_5_8_3_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_4_5_8_3) = true := by
  decide +kernel

def search_8_4_5_8_7 : List Tri := sort3 7 5 6 :: search_8_4_5_8

theorem search_8_4_5_8_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_4_5_8_7) = true := by
  decide +kernel

def search_8_4_5_8_8 : List Tri := sort3 8 5 6 :: search_8_4_5_8

theorem search_8_4_5_8_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_4_5_8_8) = true := by
  decide +kernel

theorem search_8_4_5_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_4_5_8) = true := by
  refine checkL_succ_of_children (edge := (5, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_4_5_8_1_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_4_5_8_3_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_4_5_8_7_checked
  · exact fun _ => search_8_4_5_8_8_checked

theorem search_8_4_5_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      11 (search_8_4_5) = true := by
  refine checkL_succ_of_children (edge := (2, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_4_5_6_checked
  · exact fun _ => search_8_4_5_7_checked
  · exact fun _ => search_8_4_5_8_checked

def search_8_4_6 : List Tri := sort3 6 2 4 :: search_8_4

def search_8_4_6_5 : List Tri := sort3 5 2 6 :: search_8_4_6

theorem search_8_4_6_5_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_4_6_5) = true := by
  decide +kernel

def search_8_4_6_7 : List Tri := sort3 7 2 6 :: search_8_4_6

theorem search_8_4_6_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_4_6_7) = true := by
  decide +kernel

def search_8_4_6_8 : List Tri := sort3 8 2 6 :: search_8_4_6

def search_8_4_6_8_1 : List Tri := sort3 1 4 5 :: search_8_4_6_8

theorem search_8_4_6_8_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_4_6_8_1) = true := by
  decide +kernel

def search_8_4_6_8_6 : List Tri := sort3 6 4 5 :: search_8_4_6_8

theorem search_8_4_6_8_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_4_6_8_6) = true := by
  decide +kernel

def search_8_4_6_8_7 : List Tri := sort3 7 4 5 :: search_8_4_6_8

theorem search_8_4_6_8_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_4_6_8_7) = true := by
  decide +kernel

def search_8_4_6_8_8 : List Tri := sort3 8 4 5 :: search_8_4_6_8

theorem search_8_4_6_8_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_4_6_8_8) = true := by
  decide +kernel

theorem search_8_4_6_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_4_6_8) = true := by
  refine checkL_succ_of_children (edge := (4, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_4_6_8_1_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_4_6_8_6_checked
  · exact fun _ => search_8_4_6_8_7_checked
  · exact fun _ => search_8_4_6_8_8_checked

theorem search_8_4_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      11 (search_8_4_6) = true := by
  refine checkL_succ_of_children (edge := (2, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_4_6_5_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_4_6_7_checked
  · exact fun _ => search_8_4_6_8_checked

def search_8_4_7 : List Tri := sort3 7 2 4 :: search_8_4

def search_8_4_7_5 : List Tri := sort3 5 2 7 :: search_8_4_7

theorem search_8_4_7_5_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_4_7_5) = true := by
  decide +kernel

def search_8_4_7_6 : List Tri := sort3 6 2 7 :: search_8_4_7

theorem search_8_4_7_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_4_7_6) = true := by
  decide +kernel

def search_8_4_7_8 : List Tri := sort3 8 2 7 :: search_8_4_7

def search_8_4_7_8_1 : List Tri := sort3 1 4 5 :: search_8_4_7_8

theorem search_8_4_7_8_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_4_7_8_1) = true := by
  decide +kernel

def search_8_4_7_8_6 : List Tri := sort3 6 4 5 :: search_8_4_7_8

theorem search_8_4_7_8_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_4_7_8_6) = true := by
  decide +kernel

def search_8_4_7_8_7 : List Tri := sort3 7 4 5 :: search_8_4_7_8

theorem search_8_4_7_8_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_4_7_8_7) = true := by
  decide +kernel

def search_8_4_7_8_8 : List Tri := sort3 8 4 5 :: search_8_4_7_8

theorem search_8_4_7_8_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_4_7_8_8) = true := by
  decide +kernel

theorem search_8_4_7_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_4_7_8) = true := by
  refine checkL_succ_of_children (edge := (4, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_4_7_8_1_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_4_7_8_6_checked
  · exact fun _ => search_8_4_7_8_7_checked
  · exact fun _ => search_8_4_7_8_8_checked

theorem search_8_4_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      11 (search_8_4_7) = true := by
  refine checkL_succ_of_children (edge := (2, 7)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_4_7_5_checked
  · exact fun _ => search_8_4_7_6_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_4_7_8_checked

def search_8_4_8 : List Tri := sort3 8 2 4 :: search_8_4

def search_8_4_8_1 : List Tri := sort3 1 4 5 :: search_8_4_8

theorem search_8_4_8_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_4_8_1) = true := by
  decide +kernel

def search_8_4_8_6 : List Tri := sort3 6 4 5 :: search_8_4_8

theorem search_8_4_8_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_4_8_6) = true := by
  decide +kernel

def search_8_4_8_7 : List Tri := sort3 7 4 5 :: search_8_4_8

theorem search_8_4_8_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_4_8_7) = true := by
  decide +kernel

def search_8_4_8_8 : List Tri := sort3 8 4 5 :: search_8_4_8

def search_8_4_8_8_1 : List Tri := sort3 1 5 6 :: search_8_4_8_8

theorem search_8_4_8_8_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_4_8_8_1) = true := by
  decide +kernel

def search_8_4_8_8_2 : List Tri := sort3 2 5 6 :: search_8_4_8_8

theorem search_8_4_8_8_2_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_4_8_8_2) = true := by
  decide +kernel

def search_8_4_8_8_3 : List Tri := sort3 3 5 6 :: search_8_4_8_8

theorem search_8_4_8_8_3_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_4_8_8_3) = true := by
  decide +kernel

def search_8_4_8_8_7 : List Tri := sort3 7 5 6 :: search_8_4_8_8

theorem search_8_4_8_8_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_4_8_8_7) = true := by
  decide +kernel

def search_8_4_8_8_8 : List Tri := sort3 8 5 6 :: search_8_4_8_8

theorem search_8_4_8_8_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_4_8_8_8) = true := by
  decide +kernel

theorem search_8_4_8_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_4_8_8) = true := by
  refine checkL_succ_of_children (edge := (5, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_4_8_8_1_checked
  · exact fun _ => search_8_4_8_8_2_checked
  · exact fun _ => search_8_4_8_8_3_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_4_8_8_7_checked
  · exact fun _ => search_8_4_8_8_8_checked

theorem search_8_4_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      11 (search_8_4_8) = true := by
  refine checkL_succ_of_children (edge := (4, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_4_8_1_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_4_8_6_checked
  · exact fun _ => search_8_4_8_7_checked
  · exact fun _ => search_8_4_8_8_checked

theorem search_8_4_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      12 (search_8_4) = true := by
  refine checkL_succ_of_children (edge := (2, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_4_5_checked
  · exact fun _ => search_8_4_6_checked
  · exact fun _ => search_8_4_7_checked
  · exact fun _ => search_8_4_8_checked

def search_8_5 : List Tri := sort3 5 2 3 :: search_8

def search_8_5_4 : List Tri := sort3 4 2 5 :: search_8_5

def search_8_5_4_6 : List Tri := sort3 6 2 4 :: search_8_5_4

theorem search_8_5_4_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_5_4_6) = true := by
  decide +kernel

def search_8_5_4_7 : List Tri := sort3 7 2 4 :: search_8_5_4

theorem search_8_5_4_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_5_4_7) = true := by
  decide +kernel

def search_8_5_4_8 : List Tri := sort3 8 2 4 :: search_8_5_4

def search_8_5_4_8_1 : List Tri := sort3 1 3 4 :: search_8_5_4_8

theorem search_8_5_4_8_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_5_4_8_1) = true := by
  decide +kernel

def search_8_5_4_8_6 : List Tri := sort3 6 3 4 :: search_8_5_4_8

theorem search_8_5_4_8_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_5_4_8_6) = true := by
  decide +kernel

def search_8_5_4_8_7 : List Tri := sort3 7 3 4 :: search_8_5_4_8

theorem search_8_5_4_8_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_5_4_8_7) = true := by
  decide +kernel

def search_8_5_4_8_8 : List Tri := sort3 8 3 4 :: search_8_5_4_8

theorem search_8_5_4_8_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_5_4_8_8) = true := by
  decide +kernel

theorem search_8_5_4_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_5_4_8) = true := by
  refine checkL_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_5_4_8_1_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_5_4_8_6_checked
  · exact fun _ => search_8_5_4_8_7_checked
  · exact fun _ => search_8_5_4_8_8_checked

theorem search_8_5_4_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      11 (search_8_5_4) = true := by
  refine checkL_succ_of_children (edge := (2, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_5_4_6_checked
  · exact fun _ => search_8_5_4_7_checked
  · exact fun _ => search_8_5_4_8_checked

def search_8_5_6 : List Tri := sort3 6 2 5 :: search_8_5

def search_8_5_6_4 : List Tri := sort3 4 2 6 :: search_8_5_6

theorem search_8_5_6_4_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_5_6_4) = true := by
  decide +kernel

def search_8_5_6_7 : List Tri := sort3 7 2 6 :: search_8_5_6

theorem search_8_5_6_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_5_6_7) = true := by
  decide +kernel

def search_8_5_6_8 : List Tri := sort3 8 2 6 :: search_8_5_6

def search_8_5_6_8_1 : List Tri := sort3 1 3 4 :: search_8_5_6_8

theorem search_8_5_6_8_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_5_6_8_1) = true := by
  decide +kernel

def search_8_5_6_8_5 : List Tri := sort3 5 3 4 :: search_8_5_6_8

theorem search_8_5_6_8_5_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_5_6_8_5) = true := by
  decide +kernel

def search_8_5_6_8_6 : List Tri := sort3 6 3 4 :: search_8_5_6_8

theorem search_8_5_6_8_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_5_6_8_6) = true := by
  decide +kernel

def search_8_5_6_8_7 : List Tri := sort3 7 3 4 :: search_8_5_6_8

theorem search_8_5_6_8_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_5_6_8_7) = true := by
  decide +kernel

def search_8_5_6_8_8 : List Tri := sort3 8 3 4 :: search_8_5_6_8

theorem search_8_5_6_8_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_5_6_8_8) = true := by
  decide +kernel

theorem search_8_5_6_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_5_6_8) = true := by
  refine checkL_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_5_6_8_1_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_5_6_8_5_checked
  · exact fun _ => search_8_5_6_8_6_checked
  · exact fun _ => search_8_5_6_8_7_checked
  · exact fun _ => search_8_5_6_8_8_checked

theorem search_8_5_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      11 (search_8_5_6) = true := by
  refine checkL_succ_of_children (edge := (2, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_5_6_4_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_5_6_7_checked
  · exact fun _ => search_8_5_6_8_checked

def search_8_5_7 : List Tri := sort3 7 2 5 :: search_8_5

def search_8_5_7_4 : List Tri := sort3 4 2 7 :: search_8_5_7

theorem search_8_5_7_4_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_5_7_4) = true := by
  decide +kernel

def search_8_5_7_6 : List Tri := sort3 6 2 7 :: search_8_5_7

theorem search_8_5_7_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_5_7_6) = true := by
  decide +kernel

def search_8_5_7_8 : List Tri := sort3 8 2 7 :: search_8_5_7

def search_8_5_7_8_1 : List Tri := sort3 1 3 4 :: search_8_5_7_8

theorem search_8_5_7_8_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_5_7_8_1) = true := by
  decide +kernel

def search_8_5_7_8_5 : List Tri := sort3 5 3 4 :: search_8_5_7_8

theorem search_8_5_7_8_5_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_5_7_8_5) = true := by
  decide +kernel

def search_8_5_7_8_6 : List Tri := sort3 6 3 4 :: search_8_5_7_8

theorem search_8_5_7_8_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_5_7_8_6) = true := by
  decide +kernel

def search_8_5_7_8_7 : List Tri := sort3 7 3 4 :: search_8_5_7_8

theorem search_8_5_7_8_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_5_7_8_7) = true := by
  decide +kernel

def search_8_5_7_8_8 : List Tri := sort3 8 3 4 :: search_8_5_7_8

theorem search_8_5_7_8_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_5_7_8_8) = true := by
  decide +kernel

theorem search_8_5_7_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_5_7_8) = true := by
  refine checkL_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_5_7_8_1_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_5_7_8_5_checked
  · exact fun _ => search_8_5_7_8_6_checked
  · exact fun _ => search_8_5_7_8_7_checked
  · exact fun _ => search_8_5_7_8_8_checked

theorem search_8_5_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      11 (search_8_5_7) = true := by
  refine checkL_succ_of_children (edge := (2, 7)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_5_7_4_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_5_7_6_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_5_7_8_checked

def search_8_5_8 : List Tri := sort3 8 2 5 :: search_8_5

def search_8_5_8_1 : List Tri := sort3 1 3 4 :: search_8_5_8

def search_8_5_8_1_5 : List Tri := sort3 5 1 3 :: search_8_5_8_1

theorem search_8_5_8_1_5_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_5_8_1_5) = true := by
  decide +kernel

def search_8_5_8_1_6 : List Tri := sort3 6 1 3 :: search_8_5_8_1

theorem search_8_5_8_1_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_5_8_1_6) = true := by
  decide +kernel

def search_8_5_8_1_7 : List Tri := sort3 7 1 3 :: search_8_5_8_1

theorem search_8_5_8_1_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_5_8_1_7) = true := by
  decide +kernel

theorem search_8_5_8_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_5_8_1) = true := by
  refine checkL_succ_of_children (edge := (1, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_5_8_1_5_checked
  · exact fun _ => search_8_5_8_1_6_checked
  · exact fun _ => search_8_5_8_1_7_checked
  · exact fun h => absurd h (by decide +kernel)

def search_8_5_8_5 : List Tri := sort3 5 3 4 :: search_8_5_8

theorem search_8_5_8_5_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_5_8_5) = true := by
  decide +kernel

def search_8_5_8_6 : List Tri := sort3 6 3 4 :: search_8_5_8

def search_8_5_8_6_1 : List Tri := sort3 1 3 5 :: search_8_5_8_6

theorem search_8_5_8_6_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_5_8_6_1) = true := by
  decide +kernel

def search_8_5_8_6_6 : List Tri := sort3 6 3 5 :: search_8_5_8_6

theorem search_8_5_8_6_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_5_8_6_6) = true := by
  decide +kernel

def search_8_5_8_6_7 : List Tri := sort3 7 3 5 :: search_8_5_8_6

theorem search_8_5_8_6_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_5_8_6_7) = true := by
  decide +kernel

def search_8_5_8_6_8 : List Tri := sort3 8 3 5 :: search_8_5_8_6

theorem search_8_5_8_6_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_5_8_6_8) = true := by
  decide +kernel

theorem search_8_5_8_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_5_8_6) = true := by
  refine checkL_succ_of_children (edge := (3, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_5_8_6_1_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_5_8_6_6_checked
  · exact fun _ => search_8_5_8_6_7_checked
  · exact fun _ => search_8_5_8_6_8_checked

def search_8_5_8_7 : List Tri := sort3 7 3 4 :: search_8_5_8

def search_8_5_8_7_1 : List Tri := sort3 1 3 5 :: search_8_5_8_7

theorem search_8_5_8_7_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_5_8_7_1) = true := by
  decide +kernel

def search_8_5_8_7_6 : List Tri := sort3 6 3 5 :: search_8_5_8_7

theorem search_8_5_8_7_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_5_8_7_6) = true := by
  decide +kernel

def search_8_5_8_7_7 : List Tri := sort3 7 3 5 :: search_8_5_8_7

theorem search_8_5_8_7_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_5_8_7_7) = true := by
  decide +kernel

def search_8_5_8_7_8 : List Tri := sort3 8 3 5 :: search_8_5_8_7

theorem search_8_5_8_7_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_5_8_7_8) = true := by
  decide +kernel

theorem search_8_5_8_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_5_8_7) = true := by
  refine checkL_succ_of_children (edge := (3, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_5_8_7_1_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_5_8_7_6_checked
  · exact fun _ => search_8_5_8_7_7_checked
  · exact fun _ => search_8_5_8_7_8_checked

def search_8_5_8_8 : List Tri := sort3 8 3 4 :: search_8_5_8

def search_8_5_8_8_1 : List Tri := sort3 1 3 5 :: search_8_5_8_8

theorem search_8_5_8_8_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_5_8_8_1) = true := by
  decide +kernel

def search_8_5_8_8_6 : List Tri := sort3 6 3 5 :: search_8_5_8_8

theorem search_8_5_8_8_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_5_8_8_6) = true := by
  decide +kernel

def search_8_5_8_8_7 : List Tri := sort3 7 3 5 :: search_8_5_8_8

theorem search_8_5_8_8_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_5_8_8_7) = true := by
  decide +kernel

def search_8_5_8_8_8 : List Tri := sort3 8 3 5 :: search_8_5_8_8

theorem search_8_5_8_8_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_5_8_8_8) = true := by
  decide +kernel

theorem search_8_5_8_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_5_8_8) = true := by
  refine checkL_succ_of_children (edge := (3, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_5_8_8_1_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_5_8_8_6_checked
  · exact fun _ => search_8_5_8_8_7_checked
  · exact fun _ => search_8_5_8_8_8_checked

theorem search_8_5_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      11 (search_8_5_8) = true := by
  refine checkL_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_5_8_1_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_5_8_5_checked
  · exact fun _ => search_8_5_8_6_checked
  · exact fun _ => search_8_5_8_7_checked
  · exact fun _ => search_8_5_8_8_checked

theorem search_8_5_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      12 (search_8_5) = true := by
  refine checkL_succ_of_children (edge := (2, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_5_4_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_5_6_checked
  · exact fun _ => search_8_5_7_checked
  · exact fun _ => search_8_5_8_checked

def search_8_6 : List Tri := sort3 6 2 3 :: search_8

def search_8_6_4 : List Tri := sort3 4 2 6 :: search_8_6

def search_8_6_4_5 : List Tri := sort3 5 2 4 :: search_8_6_4

theorem search_8_6_4_5_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_6_4_5) = true := by
  decide +kernel

def search_8_6_4_7 : List Tri := sort3 7 2 4 :: search_8_6_4

theorem search_8_6_4_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_6_4_7) = true := by
  decide +kernel

def search_8_6_4_8 : List Tri := sort3 8 2 4 :: search_8_6_4

def search_8_6_4_8_1 : List Tri := sort3 1 3 4 :: search_8_6_4_8

theorem search_8_6_4_8_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_6_4_8_1) = true := by
  decide +kernel

def search_8_6_4_8_5 : List Tri := sort3 5 3 4 :: search_8_6_4_8

theorem search_8_6_4_8_5_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_6_4_8_5) = true := by
  decide +kernel

def search_8_6_4_8_6 : List Tri := sort3 6 3 4 :: search_8_6_4_8

theorem search_8_6_4_8_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_6_4_8_6) = true := by
  decide +kernel

def search_8_6_4_8_7 : List Tri := sort3 7 3 4 :: search_8_6_4_8

theorem search_8_6_4_8_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_6_4_8_7) = true := by
  decide +kernel

def search_8_6_4_8_8 : List Tri := sort3 8 3 4 :: search_8_6_4_8

theorem search_8_6_4_8_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_6_4_8_8) = true := by
  decide +kernel

theorem search_8_6_4_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_6_4_8) = true := by
  refine checkL_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_6_4_8_1_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_6_4_8_5_checked
  · exact fun _ => search_8_6_4_8_6_checked
  · exact fun _ => search_8_6_4_8_7_checked
  · exact fun _ => search_8_6_4_8_8_checked

theorem search_8_6_4_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      11 (search_8_6_4) = true := by
  refine checkL_succ_of_children (edge := (2, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_6_4_5_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_6_4_7_checked
  · exact fun _ => search_8_6_4_8_checked

def search_8_6_5 : List Tri := sort3 5 2 6 :: search_8_6

def search_8_6_5_4 : List Tri := sort3 4 2 5 :: search_8_6_5

theorem search_8_6_5_4_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_6_5_4) = true := by
  decide +kernel

def search_8_6_5_7 : List Tri := sort3 7 2 5 :: search_8_6_5

theorem search_8_6_5_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_6_5_7) = true := by
  decide +kernel

def search_8_6_5_8 : List Tri := sort3 8 2 5 :: search_8_6_5

def search_8_6_5_8_1 : List Tri := sort3 1 3 4 :: search_8_6_5_8

theorem search_8_6_5_8_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_6_5_8_1) = true := by
  decide +kernel

def search_8_6_5_8_5 : List Tri := sort3 5 3 4 :: search_8_6_5_8

theorem search_8_6_5_8_5_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_6_5_8_5) = true := by
  decide +kernel

def search_8_6_5_8_6 : List Tri := sort3 6 3 4 :: search_8_6_5_8

theorem search_8_6_5_8_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_6_5_8_6) = true := by
  decide +kernel

def search_8_6_5_8_7 : List Tri := sort3 7 3 4 :: search_8_6_5_8

theorem search_8_6_5_8_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_6_5_8_7) = true := by
  decide +kernel

def search_8_6_5_8_8 : List Tri := sort3 8 3 4 :: search_8_6_5_8

theorem search_8_6_5_8_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_6_5_8_8) = true := by
  decide +kernel

theorem search_8_6_5_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_6_5_8) = true := by
  refine checkL_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_6_5_8_1_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_6_5_8_5_checked
  · exact fun _ => search_8_6_5_8_6_checked
  · exact fun _ => search_8_6_5_8_7_checked
  · exact fun _ => search_8_6_5_8_8_checked

theorem search_8_6_5_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      11 (search_8_6_5) = true := by
  refine checkL_succ_of_children (edge := (2, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_6_5_4_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_6_5_7_checked
  · exact fun _ => search_8_6_5_8_checked

def search_8_6_7 : List Tri := sort3 7 2 6 :: search_8_6

def search_8_6_7_4 : List Tri := sort3 4 2 7 :: search_8_6_7

theorem search_8_6_7_4_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_6_7_4) = true := by
  decide +kernel

def search_8_6_7_5 : List Tri := sort3 5 2 7 :: search_8_6_7

theorem search_8_6_7_5_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_6_7_5) = true := by
  decide +kernel

def search_8_6_7_8 : List Tri := sort3 8 2 7 :: search_8_6_7

def search_8_6_7_8_1 : List Tri := sort3 1 3 4 :: search_8_6_7_8

theorem search_8_6_7_8_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_6_7_8_1) = true := by
  decide +kernel

def search_8_6_7_8_5 : List Tri := sort3 5 3 4 :: search_8_6_7_8

theorem search_8_6_7_8_5_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_6_7_8_5) = true := by
  decide +kernel

def search_8_6_7_8_6 : List Tri := sort3 6 3 4 :: search_8_6_7_8

theorem search_8_6_7_8_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_6_7_8_6) = true := by
  decide +kernel

def search_8_6_7_8_7 : List Tri := sort3 7 3 4 :: search_8_6_7_8

theorem search_8_6_7_8_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_6_7_8_7) = true := by
  decide +kernel

def search_8_6_7_8_8 : List Tri := sort3 8 3 4 :: search_8_6_7_8

theorem search_8_6_7_8_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_6_7_8_8) = true := by
  decide +kernel

theorem search_8_6_7_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_6_7_8) = true := by
  refine checkL_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_6_7_8_1_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_6_7_8_5_checked
  · exact fun _ => search_8_6_7_8_6_checked
  · exact fun _ => search_8_6_7_8_7_checked
  · exact fun _ => search_8_6_7_8_8_checked

theorem search_8_6_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      11 (search_8_6_7) = true := by
  refine checkL_succ_of_children (edge := (2, 7)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_6_7_4_checked
  · exact fun _ => search_8_6_7_5_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_6_7_8_checked

def search_8_6_8 : List Tri := sort3 8 2 6 :: search_8_6

def search_8_6_8_1 : List Tri := sort3 1 3 4 :: search_8_6_8

def search_8_6_8_1_5 : List Tri := sort3 5 1 3 :: search_8_6_8_1

theorem search_8_6_8_1_5_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_6_8_1_5) = true := by
  decide +kernel

def search_8_6_8_1_6 : List Tri := sort3 6 1 3 :: search_8_6_8_1

theorem search_8_6_8_1_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_6_8_1_6) = true := by
  decide +kernel

def search_8_6_8_1_7 : List Tri := sort3 7 1 3 :: search_8_6_8_1

theorem search_8_6_8_1_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_6_8_1_7) = true := by
  decide +kernel

theorem search_8_6_8_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_6_8_1) = true := by
  refine checkL_succ_of_children (edge := (1, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_6_8_1_5_checked
  · exact fun _ => search_8_6_8_1_6_checked
  · exact fun _ => search_8_6_8_1_7_checked
  · exact fun h => absurd h (by decide +kernel)

def search_8_6_8_5 : List Tri := sort3 5 3 4 :: search_8_6_8

def search_8_6_8_5_1 : List Tri := sort3 1 3 5 :: search_8_6_8_5

theorem search_8_6_8_5_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_6_8_5_1) = true := by
  decide +kernel

def search_8_6_8_5_6 : List Tri := sort3 6 3 5 :: search_8_6_8_5

theorem search_8_6_8_5_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_6_8_5_6) = true := by
  decide +kernel

def search_8_6_8_5_7 : List Tri := sort3 7 3 5 :: search_8_6_8_5

theorem search_8_6_8_5_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_6_8_5_7) = true := by
  decide +kernel

def search_8_6_8_5_8 : List Tri := sort3 8 3 5 :: search_8_6_8_5

theorem search_8_6_8_5_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_6_8_5_8) = true := by
  decide +kernel

theorem search_8_6_8_5_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_6_8_5) = true := by
  refine checkL_succ_of_children (edge := (3, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_6_8_5_1_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_6_8_5_6_checked
  · exact fun _ => search_8_6_8_5_7_checked
  · exact fun _ => search_8_6_8_5_8_checked

def search_8_6_8_6 : List Tri := sort3 6 3 4 :: search_8_6_8

def search_8_6_8_6_1 : List Tri := sort3 1 4 5 :: search_8_6_8_6

theorem search_8_6_8_6_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_6_8_6_1) = true := by
  decide +kernel

def search_8_6_8_6_2 : List Tri := sort3 2 4 5 :: search_8_6_8_6

theorem search_8_6_8_6_2_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_6_8_6_2) = true := by
  decide +kernel

def search_8_6_8_6_6 : List Tri := sort3 6 4 5 :: search_8_6_8_6

theorem search_8_6_8_6_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_6_8_6_6) = true := by
  decide +kernel

def search_8_6_8_6_7 : List Tri := sort3 7 4 5 :: search_8_6_8_6

theorem search_8_6_8_6_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_6_8_6_7) = true := by
  decide +kernel

def search_8_6_8_6_8 : List Tri := sort3 8 4 5 :: search_8_6_8_6

theorem search_8_6_8_6_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_6_8_6_8) = true := by
  decide +kernel

theorem search_8_6_8_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_6_8_6) = true := by
  refine checkL_succ_of_children (edge := (4, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_6_8_6_1_checked
  · exact fun _ => search_8_6_8_6_2_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_6_8_6_6_checked
  · exact fun _ => search_8_6_8_6_7_checked
  · exact fun _ => search_8_6_8_6_8_checked

def search_8_6_8_7 : List Tri := sort3 7 3 4 :: search_8_6_8

def search_8_6_8_7_1 : List Tri := sort3 1 3 6 :: search_8_6_8_7

theorem search_8_6_8_7_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_6_8_7_1) = true := by
  decide +kernel

def search_8_6_8_7_5 : List Tri := sort3 5 3 6 :: search_8_6_8_7

theorem search_8_6_8_7_5_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_6_8_7_5) = true := by
  decide +kernel

def search_8_6_8_7_7 : List Tri := sort3 7 3 6 :: search_8_6_8_7

theorem search_8_6_8_7_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_6_8_7_7) = true := by
  decide +kernel

def search_8_6_8_7_8 : List Tri := sort3 8 3 6 :: search_8_6_8_7

theorem search_8_6_8_7_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_6_8_7_8) = true := by
  decide +kernel

theorem search_8_6_8_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_6_8_7) = true := by
  refine checkL_succ_of_children (edge := (3, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_6_8_7_1_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_6_8_7_5_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_6_8_7_7_checked
  · exact fun _ => search_8_6_8_7_8_checked

def search_8_6_8_8 : List Tri := sort3 8 3 4 :: search_8_6_8

def search_8_6_8_8_1 : List Tri := sort3 1 3 6 :: search_8_6_8_8

theorem search_8_6_8_8_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_6_8_8_1) = true := by
  decide +kernel

def search_8_6_8_8_5 : List Tri := sort3 5 3 6 :: search_8_6_8_8

theorem search_8_6_8_8_5_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_6_8_8_5) = true := by
  decide +kernel

def search_8_6_8_8_7 : List Tri := sort3 7 3 6 :: search_8_6_8_8

theorem search_8_6_8_8_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_6_8_8_7) = true := by
  decide +kernel

def search_8_6_8_8_8 : List Tri := sort3 8 3 6 :: search_8_6_8_8

theorem search_8_6_8_8_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_6_8_8_8) = true := by
  decide +kernel

theorem search_8_6_8_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_6_8_8) = true := by
  refine checkL_succ_of_children (edge := (3, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_6_8_8_1_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_6_8_8_5_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_6_8_8_7_checked
  · exact fun _ => search_8_6_8_8_8_checked

theorem search_8_6_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      11 (search_8_6_8) = true := by
  refine checkL_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_6_8_1_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_6_8_5_checked
  · exact fun _ => search_8_6_8_6_checked
  · exact fun _ => search_8_6_8_7_checked
  · exact fun _ => search_8_6_8_8_checked

theorem search_8_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      12 (search_8_6) = true := by
  refine checkL_succ_of_children (edge := (2, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_6_4_checked
  · exact fun _ => search_8_6_5_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_6_7_checked
  · exact fun _ => search_8_6_8_checked

def search_8_7 : List Tri := sort3 7 2 3 :: search_8

def search_8_7_4 : List Tri := sort3 4 2 7 :: search_8_7

def search_8_7_4_5 : List Tri := sort3 5 2 4 :: search_8_7_4

theorem search_8_7_4_5_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_7_4_5) = true := by
  decide +kernel

def search_8_7_4_6 : List Tri := sort3 6 2 4 :: search_8_7_4

theorem search_8_7_4_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_7_4_6) = true := by
  decide +kernel

def search_8_7_4_8 : List Tri := sort3 8 2 4 :: search_8_7_4

def search_8_7_4_8_1 : List Tri := sort3 1 3 4 :: search_8_7_4_8

theorem search_8_7_4_8_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_7_4_8_1) = true := by
  decide +kernel

def search_8_7_4_8_5 : List Tri := sort3 5 3 4 :: search_8_7_4_8

theorem search_8_7_4_8_5_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_7_4_8_5) = true := by
  decide +kernel

def search_8_7_4_8_6 : List Tri := sort3 6 3 4 :: search_8_7_4_8

theorem search_8_7_4_8_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_7_4_8_6) = true := by
  decide +kernel

def search_8_7_4_8_7 : List Tri := sort3 7 3 4 :: search_8_7_4_8

theorem search_8_7_4_8_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_7_4_8_7) = true := by
  decide +kernel

def search_8_7_4_8_8 : List Tri := sort3 8 3 4 :: search_8_7_4_8

theorem search_8_7_4_8_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_7_4_8_8) = true := by
  decide +kernel

theorem search_8_7_4_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_7_4_8) = true := by
  refine checkL_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_7_4_8_1_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_7_4_8_5_checked
  · exact fun _ => search_8_7_4_8_6_checked
  · exact fun _ => search_8_7_4_8_7_checked
  · exact fun _ => search_8_7_4_8_8_checked

theorem search_8_7_4_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      11 (search_8_7_4) = true := by
  refine checkL_succ_of_children (edge := (2, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_7_4_5_checked
  · exact fun _ => search_8_7_4_6_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_7_4_8_checked

def search_8_7_5 : List Tri := sort3 5 2 7 :: search_8_7

def search_8_7_5_4 : List Tri := sort3 4 2 5 :: search_8_7_5

theorem search_8_7_5_4_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_7_5_4) = true := by
  decide +kernel

def search_8_7_5_6 : List Tri := sort3 6 2 5 :: search_8_7_5

theorem search_8_7_5_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_7_5_6) = true := by
  decide +kernel

def search_8_7_5_8 : List Tri := sort3 8 2 5 :: search_8_7_5

def search_8_7_5_8_1 : List Tri := sort3 1 3 4 :: search_8_7_5_8

theorem search_8_7_5_8_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_7_5_8_1) = true := by
  decide +kernel

def search_8_7_5_8_5 : List Tri := sort3 5 3 4 :: search_8_7_5_8

theorem search_8_7_5_8_5_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_7_5_8_5) = true := by
  decide +kernel

def search_8_7_5_8_6 : List Tri := sort3 6 3 4 :: search_8_7_5_8

theorem search_8_7_5_8_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_7_5_8_6) = true := by
  decide +kernel

def search_8_7_5_8_7 : List Tri := sort3 7 3 4 :: search_8_7_5_8

theorem search_8_7_5_8_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_7_5_8_7) = true := by
  decide +kernel

def search_8_7_5_8_8 : List Tri := sort3 8 3 4 :: search_8_7_5_8

theorem search_8_7_5_8_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_7_5_8_8) = true := by
  decide +kernel

theorem search_8_7_5_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_7_5_8) = true := by
  refine checkL_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_7_5_8_1_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_7_5_8_5_checked
  · exact fun _ => search_8_7_5_8_6_checked
  · exact fun _ => search_8_7_5_8_7_checked
  · exact fun _ => search_8_7_5_8_8_checked

theorem search_8_7_5_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      11 (search_8_7_5) = true := by
  refine checkL_succ_of_children (edge := (2, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_7_5_4_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_7_5_6_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_7_5_8_checked

def search_8_7_6 : List Tri := sort3 6 2 7 :: search_8_7

def search_8_7_6_4 : List Tri := sort3 4 2 6 :: search_8_7_6

theorem search_8_7_6_4_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_7_6_4) = true := by
  decide +kernel

def search_8_7_6_5 : List Tri := sort3 5 2 6 :: search_8_7_6

theorem search_8_7_6_5_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_7_6_5) = true := by
  decide +kernel

def search_8_7_6_8 : List Tri := sort3 8 2 6 :: search_8_7_6

def search_8_7_6_8_1 : List Tri := sort3 1 3 4 :: search_8_7_6_8

theorem search_8_7_6_8_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_7_6_8_1) = true := by
  decide +kernel

def search_8_7_6_8_5 : List Tri := sort3 5 3 4 :: search_8_7_6_8

theorem search_8_7_6_8_5_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_7_6_8_5) = true := by
  decide +kernel

def search_8_7_6_8_6 : List Tri := sort3 6 3 4 :: search_8_7_6_8

theorem search_8_7_6_8_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_7_6_8_6) = true := by
  decide +kernel

def search_8_7_6_8_7 : List Tri := sort3 7 3 4 :: search_8_7_6_8

theorem search_8_7_6_8_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_7_6_8_7) = true := by
  decide +kernel

def search_8_7_6_8_8 : List Tri := sort3 8 3 4 :: search_8_7_6_8

theorem search_8_7_6_8_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_7_6_8_8) = true := by
  decide +kernel

theorem search_8_7_6_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_7_6_8) = true := by
  refine checkL_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_7_6_8_1_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_7_6_8_5_checked
  · exact fun _ => search_8_7_6_8_6_checked
  · exact fun _ => search_8_7_6_8_7_checked
  · exact fun _ => search_8_7_6_8_8_checked

theorem search_8_7_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      11 (search_8_7_6) = true := by
  refine checkL_succ_of_children (edge := (2, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_7_6_4_checked
  · exact fun _ => search_8_7_6_5_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_7_6_8_checked

def search_8_7_8 : List Tri := sort3 8 2 7 :: search_8_7

def search_8_7_8_1 : List Tri := sort3 1 3 4 :: search_8_7_8

def search_8_7_8_1_5 : List Tri := sort3 5 1 3 :: search_8_7_8_1

theorem search_8_7_8_1_5_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_7_8_1_5) = true := by
  decide +kernel

def search_8_7_8_1_6 : List Tri := sort3 6 1 3 :: search_8_7_8_1

theorem search_8_7_8_1_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_7_8_1_6) = true := by
  decide +kernel

def search_8_7_8_1_7 : List Tri := sort3 7 1 3 :: search_8_7_8_1

theorem search_8_7_8_1_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_7_8_1_7) = true := by
  decide +kernel

theorem search_8_7_8_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_7_8_1) = true := by
  refine checkL_succ_of_children (edge := (1, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_7_8_1_5_checked
  · exact fun _ => search_8_7_8_1_6_checked
  · exact fun _ => search_8_7_8_1_7_checked
  · exact fun h => absurd h (by decide +kernel)

def search_8_7_8_5 : List Tri := sort3 5 3 4 :: search_8_7_8

def search_8_7_8_5_1 : List Tri := sort3 1 3 5 :: search_8_7_8_5

theorem search_8_7_8_5_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_7_8_5_1) = true := by
  decide +kernel

def search_8_7_8_5_6 : List Tri := sort3 6 3 5 :: search_8_7_8_5

theorem search_8_7_8_5_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_7_8_5_6) = true := by
  decide +kernel

def search_8_7_8_5_7 : List Tri := sort3 7 3 5 :: search_8_7_8_5

theorem search_8_7_8_5_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_7_8_5_7) = true := by
  decide +kernel

def search_8_7_8_5_8 : List Tri := sort3 8 3 5 :: search_8_7_8_5

theorem search_8_7_8_5_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_7_8_5_8) = true := by
  decide +kernel

theorem search_8_7_8_5_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_7_8_5) = true := by
  refine checkL_succ_of_children (edge := (3, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_7_8_5_1_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_7_8_5_6_checked
  · exact fun _ => search_8_7_8_5_7_checked
  · exact fun _ => search_8_7_8_5_8_checked

def search_8_7_8_6 : List Tri := sort3 6 3 4 :: search_8_7_8

def search_8_7_8_6_1 : List Tri := sort3 1 3 6 :: search_8_7_8_6

theorem search_8_7_8_6_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_7_8_6_1) = true := by
  decide +kernel

def search_8_7_8_6_5 : List Tri := sort3 5 3 6 :: search_8_7_8_6

theorem search_8_7_8_6_5_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_7_8_6_5) = true := by
  decide +kernel

def search_8_7_8_6_7 : List Tri := sort3 7 3 6 :: search_8_7_8_6

theorem search_8_7_8_6_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_7_8_6_7) = true := by
  decide +kernel

def search_8_7_8_6_8 : List Tri := sort3 8 3 6 :: search_8_7_8_6

theorem search_8_7_8_6_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_7_8_6_8) = true := by
  decide +kernel

theorem search_8_7_8_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_7_8_6) = true := by
  refine checkL_succ_of_children (edge := (3, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_7_8_6_1_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_7_8_6_5_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_7_8_6_7_checked
  · exact fun _ => search_8_7_8_6_8_checked

def search_8_7_8_7 : List Tri := sort3 7 3 4 :: search_8_7_8

def search_8_7_8_7_1 : List Tri := sort3 1 4 5 :: search_8_7_8_7

theorem search_8_7_8_7_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_7_8_7_1) = true := by
  decide +kernel

def search_8_7_8_7_2 : List Tri := sort3 2 4 5 :: search_8_7_8_7

theorem search_8_7_8_7_2_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_7_8_7_2) = true := by
  decide +kernel

def search_8_7_8_7_6 : List Tri := sort3 6 4 5 :: search_8_7_8_7

theorem search_8_7_8_7_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_7_8_7_6) = true := by
  decide +kernel

def search_8_7_8_7_7 : List Tri := sort3 7 4 5 :: search_8_7_8_7

theorem search_8_7_8_7_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_7_8_7_7) = true := by
  decide +kernel

def search_8_7_8_7_8 : List Tri := sort3 8 4 5 :: search_8_7_8_7

theorem search_8_7_8_7_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_7_8_7_8) = true := by
  decide +kernel

theorem search_8_7_8_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_7_8_7) = true := by
  refine checkL_succ_of_children (edge := (4, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_7_8_7_1_checked
  · exact fun _ => search_8_7_8_7_2_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_7_8_7_6_checked
  · exact fun _ => search_8_7_8_7_7_checked
  · exact fun _ => search_8_7_8_7_8_checked

def search_8_7_8_8 : List Tri := sort3 8 3 4 :: search_8_7_8

theorem search_8_7_8_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_7_8_8) = true := by
  decide +kernel

theorem search_8_7_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      11 (search_8_7_8) = true := by
  refine checkL_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_7_8_1_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_7_8_5_checked
  · exact fun _ => search_8_7_8_6_checked
  · exact fun _ => search_8_7_8_7_checked
  · exact fun _ => search_8_7_8_8_checked

theorem search_8_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      12 (search_8_7) = true := by
  refine checkL_succ_of_children (edge := (2, 7)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_7_4_checked
  · exact fun _ => search_8_7_5_checked
  · exact fun _ => search_8_7_6_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_7_8_checked

def search_8_8 : List Tri := sort3 8 2 3 :: search_8

def search_8_8_1 : List Tri := sort3 1 3 4 :: search_8_8

def search_8_8_1_5 : List Tri := sort3 5 1 3 :: search_8_8_1

theorem search_8_8_1_5_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_8_1_5) = true := by
  decide +kernel

def search_8_8_1_6 : List Tri := sort3 6 1 3 :: search_8_8_1

theorem search_8_8_1_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_8_1_6) = true := by
  decide +kernel

def search_8_8_1_7 : List Tri := sort3 7 1 3 :: search_8_8_1

theorem search_8_8_1_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_8_1_7) = true := by
  decide +kernel

theorem search_8_8_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      11 (search_8_8_1) = true := by
  refine checkL_succ_of_children (edge := (1, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_8_1_5_checked
  · exact fun _ => search_8_8_1_6_checked
  · exact fun _ => search_8_8_1_7_checked
  · exact fun h => absurd h (by decide +kernel)

def search_8_8_5 : List Tri := sort3 5 3 4 :: search_8_8

def search_8_8_5_1 : List Tri := sort3 1 3 5 :: search_8_8_5

theorem search_8_8_5_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_8_5_1) = true := by
  decide +kernel

def search_8_8_5_6 : List Tri := sort3 6 3 5 :: search_8_8_5

theorem search_8_8_5_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_8_5_6) = true := by
  decide +kernel

def search_8_8_5_7 : List Tri := sort3 7 3 5 :: search_8_8_5

theorem search_8_8_5_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_8_5_7) = true := by
  decide +kernel

def search_8_8_5_8 : List Tri := sort3 8 3 5 :: search_8_8_5

def search_8_8_5_8_1 : List Tri := sort3 1 5 6 :: search_8_8_5_8

theorem search_8_8_5_8_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_8_5_8_1) = true := by
  decide +kernel

def search_8_8_5_8_2 : List Tri := sort3 2 5 6 :: search_8_8_5_8

theorem search_8_8_5_8_2_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_8_5_8_2) = true := by
  decide +kernel

def search_8_8_5_8_7 : List Tri := sort3 7 5 6 :: search_8_8_5_8

theorem search_8_8_5_8_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_8_5_8_7) = true := by
  decide +kernel

def search_8_8_5_8_8 : List Tri := sort3 8 5 6 :: search_8_8_5_8

theorem search_8_8_5_8_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_8_5_8_8) = true := by
  decide +kernel

theorem search_8_8_5_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_8_5_8) = true := by
  refine checkL_succ_of_children (edge := (5, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_8_5_8_1_checked
  · exact fun _ => search_8_8_5_8_2_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_8_5_8_7_checked
  · exact fun _ => search_8_8_5_8_8_checked

theorem search_8_8_5_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      11 (search_8_8_5) = true := by
  refine checkL_succ_of_children (edge := (3, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_8_5_1_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_8_5_6_checked
  · exact fun _ => search_8_8_5_7_checked
  · exact fun _ => search_8_8_5_8_checked

def search_8_8_6 : List Tri := sort3 6 3 4 :: search_8_8

def search_8_8_6_1 : List Tri := sort3 1 3 6 :: search_8_8_6

theorem search_8_8_6_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_8_6_1) = true := by
  decide +kernel

def search_8_8_6_5 : List Tri := sort3 5 3 6 :: search_8_8_6

theorem search_8_8_6_5_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_8_6_5) = true := by
  decide +kernel

def search_8_8_6_7 : List Tri := sort3 7 3 6 :: search_8_8_6

theorem search_8_8_6_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_8_6_7) = true := by
  decide +kernel

def search_8_8_6_8 : List Tri := sort3 8 3 6 :: search_8_8_6

def search_8_8_6_8_1 : List Tri := sort3 1 4 5 :: search_8_8_6_8

theorem search_8_8_6_8_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_8_6_8_1) = true := by
  decide +kernel

def search_8_8_6_8_2 : List Tri := sort3 2 4 5 :: search_8_8_6_8

theorem search_8_8_6_8_2_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_8_6_8_2) = true := by
  decide +kernel

def search_8_8_6_8_6 : List Tri := sort3 6 4 5 :: search_8_8_6_8

theorem search_8_8_6_8_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_8_6_8_6) = true := by
  decide +kernel

def search_8_8_6_8_7 : List Tri := sort3 7 4 5 :: search_8_8_6_8

theorem search_8_8_6_8_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_8_6_8_7) = true := by
  decide +kernel

def search_8_8_6_8_8 : List Tri := sort3 8 4 5 :: search_8_8_6_8

theorem search_8_8_6_8_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_8_6_8_8) = true := by
  decide +kernel

theorem search_8_8_6_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_8_6_8) = true := by
  refine checkL_succ_of_children (edge := (4, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_8_6_8_1_checked
  · exact fun _ => search_8_8_6_8_2_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_8_6_8_6_checked
  · exact fun _ => search_8_8_6_8_7_checked
  · exact fun _ => search_8_8_6_8_8_checked

theorem search_8_8_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      11 (search_8_8_6) = true := by
  refine checkL_succ_of_children (edge := (3, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_8_6_1_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_8_6_5_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_8_6_7_checked
  · exact fun _ => search_8_8_6_8_checked

def search_8_8_7 : List Tri := sort3 7 3 4 :: search_8_8

def search_8_8_7_1 : List Tri := sort3 1 3 7 :: search_8_8_7

theorem search_8_8_7_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_8_7_1) = true := by
  decide +kernel

def search_8_8_7_5 : List Tri := sort3 5 3 7 :: search_8_8_7

theorem search_8_8_7_5_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_8_7_5) = true := by
  decide +kernel

def search_8_8_7_6 : List Tri := sort3 6 3 7 :: search_8_8_7

theorem search_8_8_7_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_8_7_6) = true := by
  decide +kernel

def search_8_8_7_8 : List Tri := sort3 8 3 7 :: search_8_8_7

def search_8_8_7_8_1 : List Tri := sort3 1 4 5 :: search_8_8_7_8

theorem search_8_8_7_8_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_8_7_8_1) = true := by
  decide +kernel

def search_8_8_7_8_2 : List Tri := sort3 2 4 5 :: search_8_8_7_8

theorem search_8_8_7_8_2_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_8_7_8_2) = true := by
  decide +kernel

def search_8_8_7_8_6 : List Tri := sort3 6 4 5 :: search_8_8_7_8

theorem search_8_8_7_8_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_8_7_8_6) = true := by
  decide +kernel

def search_8_8_7_8_7 : List Tri := sort3 7 4 5 :: search_8_8_7_8

theorem search_8_8_7_8_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_8_7_8_7) = true := by
  decide +kernel

def search_8_8_7_8_8 : List Tri := sort3 8 4 5 :: search_8_8_7_8

theorem search_8_8_7_8_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_8_7_8_8) = true := by
  decide +kernel

theorem search_8_8_7_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_8_7_8) = true := by
  refine checkL_succ_of_children (edge := (4, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_8_7_8_1_checked
  · exact fun _ => search_8_8_7_8_2_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_8_7_8_6_checked
  · exact fun _ => search_8_8_7_8_7_checked
  · exact fun _ => search_8_8_7_8_8_checked

theorem search_8_8_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      11 (search_8_8_7) = true := by
  refine checkL_succ_of_children (edge := (3, 7)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_8_7_1_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_8_7_5_checked
  · exact fun _ => search_8_8_7_6_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_8_7_8_checked

def search_8_8_8 : List Tri := sort3 8 3 4 :: search_8_8

def search_8_8_8_1 : List Tri := sort3 1 4 5 :: search_8_8_8

theorem search_8_8_8_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_8_8_1) = true := by
  decide +kernel

def search_8_8_8_2 : List Tri := sort3 2 4 5 :: search_8_8_8

theorem search_8_8_8_2_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_8_8_2) = true := by
  decide +kernel

def search_8_8_8_6 : List Tri := sort3 6 4 5 :: search_8_8_8

def search_8_8_8_6_1 : List Tri := sort3 1 4 6 :: search_8_8_8_6

theorem search_8_8_8_6_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_8_8_6_1) = true := by
  decide +kernel

def search_8_8_8_6_2 : List Tri := sort3 2 4 6 :: search_8_8_8_6

theorem search_8_8_8_6_2_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_8_8_6_2) = true := by
  decide +kernel

def search_8_8_8_6_7 : List Tri := sort3 7 4 6 :: search_8_8_8_6

theorem search_8_8_8_6_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_8_8_6_7) = true := by
  decide +kernel

def search_8_8_8_6_8 : List Tri := sort3 8 4 6 :: search_8_8_8_6

theorem search_8_8_8_6_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_8_8_6_8) = true := by
  decide +kernel

theorem search_8_8_8_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_8_8_6) = true := by
  refine checkL_succ_of_children (edge := (4, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_8_8_6_1_checked
  · exact fun _ => search_8_8_8_6_2_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_8_8_6_7_checked
  · exact fun _ => search_8_8_8_6_8_checked

def search_8_8_8_7 : List Tri := sort3 7 4 5 :: search_8_8_8

def search_8_8_8_7_1 : List Tri := sort3 1 4 7 :: search_8_8_8_7

theorem search_8_8_8_7_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_8_8_7_1) = true := by
  decide +kernel

def search_8_8_8_7_2 : List Tri := sort3 2 4 7 :: search_8_8_8_7

theorem search_8_8_8_7_2_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_8_8_7_2) = true := by
  decide +kernel

def search_8_8_8_7_6 : List Tri := sort3 6 4 7 :: search_8_8_8_7

theorem search_8_8_8_7_6_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_8_8_7_6) = true := by
  decide +kernel

def search_8_8_8_7_8 : List Tri := sort3 8 4 7 :: search_8_8_8_7

theorem search_8_8_8_7_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_8_8_7_8) = true := by
  decide +kernel

theorem search_8_8_8_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_8_8_7) = true := by
  refine checkL_succ_of_children (edge := (4, 7)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_8_8_7_1_checked
  · exact fun _ => search_8_8_8_7_2_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_8_8_7_6_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_8_8_7_8_checked

def search_8_8_8_8 : List Tri := sort3 8 4 5 :: search_8_8_8

def search_8_8_8_8_1 : List Tri := sort3 1 5 6 :: search_8_8_8_8

theorem search_8_8_8_8_1_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_8_8_8_1) = true := by
  decide +kernel

def search_8_8_8_8_2 : List Tri := sort3 2 5 6 :: search_8_8_8_8

theorem search_8_8_8_8_2_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_8_8_8_2) = true := by
  decide +kernel

def search_8_8_8_8_3 : List Tri := sort3 3 5 6 :: search_8_8_8_8

theorem search_8_8_8_8_3_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_8_8_8_3) = true := by
  decide +kernel

def search_8_8_8_8_7 : List Tri := sort3 7 5 6 :: search_8_8_8_8

theorem search_8_8_8_8_7_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_8_8_8_7) = true := by
  decide +kernel

def search_8_8_8_8_8 : List Tri := sort3 8 5 6 :: search_8_8_8_8

theorem search_8_8_8_8_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      9 (search_8_8_8_8_8) = true := by
  decide +kernel

theorem search_8_8_8_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      10 (search_8_8_8_8) = true := by
  refine checkL_succ_of_children (edge := (5, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_8_8_8_1_checked
  · exact fun _ => search_8_8_8_8_2_checked
  · exact fun _ => search_8_8_8_8_3_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_8_8_8_7_checked
  · exact fun _ => search_8_8_8_8_8_checked

theorem search_8_8_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      11 (search_8_8_8) = true := by
  refine checkL_succ_of_children (edge := (4, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_8_8_1_checked
  · exact fun _ => search_8_8_8_2_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_8_8_6_checked
  · exact fun _ => search_8_8_8_7_checked
  · exact fun _ => search_8_8_8_8_checked

theorem search_8_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      12 (search_8_8) = true := by
  refine checkL_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_8_1_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_8_5_checked
  · exact fun _ => search_8_8_6_checked
  · exact fun _ => search_8_8_7_checked
  · exact fun _ => search_8_8_8_checked

theorem search_8_checked :
    checkL 9 8 (fanL 8) (acceptL targets witnesses hints 9)
      13 (search_8) = true := by
  refine checkL_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_8_4_checked
  · exact fun _ => search_8_5_checked
  · exact fun _ => search_8_6_checked
  · exact fun _ => search_8_7_checked
  · exact fun _ => search_8_8_checked

end Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree8
