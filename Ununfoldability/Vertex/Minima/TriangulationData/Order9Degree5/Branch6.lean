module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree5.Witnesses

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree5

open TriangulationSearch

def search_6 : List Tri := sort3 6 1 2 :: (fanL 5)

def search_6_3 : List Tri := sort3 3 1 5 :: search_6

theorem search_6_3_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      12 (search_6_3) = true := by
  decide +kernel

def search_6_4 : List Tri := sort3 4 1 5 :: search_6

def search_6_4_6 : List Tri := sort3 6 1 4 :: search_6_4

theorem search_6_4_6_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      11 (search_6_4_6) = true := by
  decide +kernel

theorem search_6_4_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      12 (search_6_4) = true := by
  refine checkL_succ_of_children (edge := (1, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_4_6_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)

def search_6_6 : List Tri := sort3 6 1 5 :: search_6

def search_6_6_4 : List Tri := sort3 4 2 3 :: search_6_6

theorem search_6_6_4_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      11 (search_6_6_4) = true := by
  decide +kernel

def search_6_6_6 : List Tri := sort3 6 2 3 :: search_6_6

def search_6_6_6_5 : List Tri := sort3 5 3 4 :: search_6_6_6

theorem search_6_6_6_5_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      10 (search_6_6_6_5) = true := by
  decide +kernel

def search_6_6_6_6 : List Tri := sort3 6 3 4 :: search_6_6_6

theorem search_6_6_6_6_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      10 (search_6_6_6_6) = true := by
  decide +kernel

def search_6_6_6_7 : List Tri := sort3 7 3 4 :: search_6_6_6

theorem search_6_6_6_7_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      10 (search_6_6_6_7) = true := by
  decide +kernel

def search_6_6_6_8 : List Tri := sort3 8 3 4 :: search_6_6_6

theorem search_6_6_6_8_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      10 (search_6_6_6_8) = true := by
  decide +kernel

theorem search_6_6_6_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      11 (search_6_6_6) = true := by
  refine checkL_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_6_6_5_checked
  · exact fun _ => search_6_6_6_6_checked
  · exact fun _ => search_6_6_6_7_checked
  · exact fun _ => search_6_6_6_8_checked

def search_6_6_7 : List Tri := sort3 7 2 3 :: search_6_6

def search_6_6_7_7 : List Tri := sort3 7 2 6 :: search_6_6_7

def search_6_6_7_7_5 : List Tri := sort3 5 3 4 :: search_6_6_7_7

theorem search_6_6_7_7_5_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      9 (search_6_6_7_7_5) = true := by
  decide +kernel

def search_6_6_7_7_7 : List Tri := sort3 7 3 4 :: search_6_6_7_7

theorem search_6_6_7_7_7_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      9 (search_6_6_7_7_7) = true := by
  decide +kernel

def search_6_6_7_7_8 : List Tri := sort3 8 3 4 :: search_6_6_7_7

theorem search_6_6_7_7_8_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      9 (search_6_6_7_7_8) = true := by
  decide +kernel

theorem search_6_6_7_7_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      10 (search_6_6_7_7) = true := by
  refine checkL_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_6_7_7_5_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_6_7_7_7_checked
  · exact fun _ => search_6_6_7_7_8_checked

theorem search_6_6_7_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      11 (search_6_6_7) = true := by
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
  · exact fun _ => search_6_6_7_7_checked
  · exact fun h => absurd h (by decide +kernel)

def search_6_6_8 : List Tri := sort3 8 2 3 :: search_6_6

def search_6_6_8_8 : List Tri := sort3 8 2 6 :: search_6_6_8

def search_6_6_8_8_5 : List Tri := sort3 5 3 4 :: search_6_6_8_8

theorem search_6_6_8_8_5_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      9 (search_6_6_8_8_5) = true := by
  decide +kernel

def search_6_6_8_8_7 : List Tri := sort3 7 3 4 :: search_6_6_8_8

theorem search_6_6_8_8_7_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      9 (search_6_6_8_8_7) = true := by
  decide +kernel

def search_6_6_8_8_8 : List Tri := sort3 8 3 4 :: search_6_6_8_8

theorem search_6_6_8_8_8_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      9 (search_6_6_8_8_8) = true := by
  decide +kernel

theorem search_6_6_8_8_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      10 (search_6_6_8_8) = true := by
  refine checkL_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_6_8_8_5_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_6_8_8_7_checked
  · exact fun _ => search_6_6_8_8_8_checked

theorem search_6_6_8_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      11 (search_6_6_8) = true := by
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
  · exact fun _ => search_6_6_8_8_checked

theorem search_6_6_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      12 (search_6_6) = true := by
  refine checkL_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_6_4_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_6_6_checked
  · exact fun _ => search_6_6_7_checked
  · exact fun _ => search_6_6_8_checked

def search_6_7 : List Tri := sort3 7 1 5 :: search_6

def search_6_7_7 : List Tri := sort3 7 1 6 :: search_6_7

def search_6_7_7_4 : List Tri := sort3 4 2 3 :: search_6_7_7

theorem search_6_7_7_4_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      10 (search_6_7_7_4) = true := by
  decide +kernel

def search_6_7_7_6 : List Tri := sort3 6 2 3 :: search_6_7_7

def search_6_7_7_6_5 : List Tri := sort3 5 3 4 :: search_6_7_7_6

theorem search_6_7_7_6_5_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      9 (search_6_7_7_6_5) = true := by
  decide +kernel

def search_6_7_7_6_6 : List Tri := sort3 6 3 4 :: search_6_7_7_6

theorem search_6_7_7_6_6_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      9 (search_6_7_7_6_6) = true := by
  decide +kernel

def search_6_7_7_6_7 : List Tri := sort3 7 3 4 :: search_6_7_7_6

theorem search_6_7_7_6_7_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      9 (search_6_7_7_6_7) = true := by
  decide +kernel

def search_6_7_7_6_8 : List Tri := sort3 8 3 4 :: search_6_7_7_6

theorem search_6_7_7_6_8_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      9 (search_6_7_7_6_8) = true := by
  decide +kernel

theorem search_6_7_7_6_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      10 (search_6_7_7_6) = true := by
  refine checkL_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_7_7_6_5_checked
  · exact fun _ => search_6_7_7_6_6_checked
  · exact fun _ => search_6_7_7_6_7_checked
  · exact fun _ => search_6_7_7_6_8_checked

def search_6_7_7_7 : List Tri := sort3 7 2 3 :: search_6_7_7

theorem search_6_7_7_7_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      10 (search_6_7_7_7) = true := by
  decide +kernel

def search_6_7_7_8 : List Tri := sort3 8 2 3 :: search_6_7_7

theorem search_6_7_7_8_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      10 (search_6_7_7_8) = true := by
  decide +kernel

theorem search_6_7_7_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      11 (search_6_7_7) = true := by
  refine checkL_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_7_7_4_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_7_7_6_checked
  · exact fun _ => search_6_7_7_7_checked
  · exact fun _ => search_6_7_7_8_checked

theorem search_6_7_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      12 (search_6_7) = true := by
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
  · exact fun _ => search_6_7_7_checked
  · exact fun h => absurd h (by decide +kernel)

def search_6_8 : List Tri := sort3 8 1 5 :: search_6

def search_6_8_8 : List Tri := sort3 8 1 6 :: search_6_8

def search_6_8_8_4 : List Tri := sort3 4 2 3 :: search_6_8_8

theorem search_6_8_8_4_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      10 (search_6_8_8_4) = true := by
  decide +kernel

def search_6_8_8_6 : List Tri := sort3 6 2 3 :: search_6_8_8

def search_6_8_8_6_5 : List Tri := sort3 5 3 4 :: search_6_8_8_6

theorem search_6_8_8_6_5_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      9 (search_6_8_8_6_5) = true := by
  decide +kernel

def search_6_8_8_6_6 : List Tri := sort3 6 3 4 :: search_6_8_8_6

theorem search_6_8_8_6_6_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      9 (search_6_8_8_6_6) = true := by
  decide +kernel

def search_6_8_8_6_7 : List Tri := sort3 7 3 4 :: search_6_8_8_6

theorem search_6_8_8_6_7_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      9 (search_6_8_8_6_7) = true := by
  decide +kernel

def search_6_8_8_6_8 : List Tri := sort3 8 3 4 :: search_6_8_8_6

theorem search_6_8_8_6_8_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      9 (search_6_8_8_6_8) = true := by
  decide +kernel

theorem search_6_8_8_6_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      10 (search_6_8_8_6) = true := by
  refine checkL_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_8_8_6_5_checked
  · exact fun _ => search_6_8_8_6_6_checked
  · exact fun _ => search_6_8_8_6_7_checked
  · exact fun _ => search_6_8_8_6_8_checked

def search_6_8_8_7 : List Tri := sort3 7 2 3 :: search_6_8_8

theorem search_6_8_8_7_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      10 (search_6_8_8_7) = true := by
  decide +kernel

def search_6_8_8_8 : List Tri := sort3 8 2 3 :: search_6_8_8

theorem search_6_8_8_8_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      10 (search_6_8_8_8) = true := by
  decide +kernel

theorem search_6_8_8_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      11 (search_6_8_8) = true := by
  refine checkL_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_8_8_4_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_8_8_6_checked
  · exact fun _ => search_6_8_8_7_checked
  · exact fun _ => search_6_8_8_8_checked

theorem search_6_8_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      12 (search_6_8) = true := by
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
  · exact fun _ => search_6_8_8_checked

theorem search_6_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      13 (search_6) = true := by
  refine checkL_succ_of_children (edge := (1, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_3_checked
  · exact fun _ => search_6_4_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_6_checked
  · exact fun _ => search_6_7_checked
  · exact fun _ => search_6_8_checked

end Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree5
