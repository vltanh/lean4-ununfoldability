module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree7.Witnesses

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree7

open TriangulationSearch

def search_6 : List Tri := sort3 6 1 2 :: (fanL 7)

def search_6_3 : List Tri := sort3 3 1 6 :: search_6

def search_6_3_4 : List Tri := sort3 4 1 3 :: search_6_3

theorem search_6_3_4_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      9 (search_6_3_4) = true := by
  decide +kernel

def search_6_3_5 : List Tri := sort3 5 1 3 :: search_6_3

theorem search_6_3_5_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      9 (search_6_3_5) = true := by
  decide +kernel

def search_6_3_7 : List Tri := sort3 7 1 3 :: search_6_3

def search_6_3_7_4 : List Tri := sort3 4 2 3 :: search_6_3_7

theorem search_6_3_7_4_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      8 (search_6_3_7_4) = true := by
  decide +kernel

def search_6_3_7_5 : List Tri := sort3 5 2 3 :: search_6_3_7

theorem search_6_3_7_5_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      8 (search_6_3_7_5) = true := by
  decide +kernel

def search_6_3_7_6 : List Tri := sort3 6 2 3 :: search_6_3_7

theorem search_6_3_7_6_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      8 (search_6_3_7_6) = true := by
  decide +kernel

def search_6_3_7_7 : List Tri := sort3 7 2 3 :: search_6_3_7

theorem search_6_3_7_7_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      8 (search_6_3_7_7) = true := by
  decide +kernel

theorem search_6_3_7_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      9 (search_6_3_7) = true := by
  refine checkL_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_3_7_4_checked
  · exact fun _ => search_6_3_7_5_checked
  · exact fun _ => search_6_3_7_6_checked
  · exact fun _ => search_6_3_7_7_checked

theorem search_6_3_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      10 (search_6_3) = true := by
  refine checkL_succ_of_children (edge := (1, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_3_4_checked
  · exact fun _ => search_6_3_5_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_3_7_checked

def search_6_4 : List Tri := sort3 4 1 6 :: search_6

def search_6_4_3 : List Tri := sort3 3 1 4 :: search_6_4

theorem search_6_4_3_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      9 (search_6_4_3) = true := by
  decide +kernel

def search_6_4_5 : List Tri := sort3 5 1 4 :: search_6_4

theorem search_6_4_5_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      9 (search_6_4_5) = true := by
  decide +kernel

def search_6_4_7 : List Tri := sort3 7 1 4 :: search_6_4

def search_6_4_7_4 : List Tri := sort3 4 2 3 :: search_6_4_7

theorem search_6_4_7_4_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      8 (search_6_4_7_4) = true := by
  decide +kernel

def search_6_4_7_5 : List Tri := sort3 5 2 3 :: search_6_4_7

theorem search_6_4_7_5_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      8 (search_6_4_7_5) = true := by
  decide +kernel

def search_6_4_7_6 : List Tri := sort3 6 2 3 :: search_6_4_7

theorem search_6_4_7_6_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      8 (search_6_4_7_6) = true := by
  decide +kernel

def search_6_4_7_7 : List Tri := sort3 7 2 3 :: search_6_4_7

theorem search_6_4_7_7_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      8 (search_6_4_7_7) = true := by
  decide +kernel

theorem search_6_4_7_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      9 (search_6_4_7) = true := by
  refine checkL_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_4_7_4_checked
  · exact fun _ => search_6_4_7_5_checked
  · exact fun _ => search_6_4_7_6_checked
  · exact fun _ => search_6_4_7_7_checked

theorem search_6_4_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      10 (search_6_4) = true := by
  refine checkL_succ_of_children (edge := (1, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_4_3_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_4_5_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_4_7_checked

def search_6_5 : List Tri := sort3 5 1 6 :: search_6

def search_6_5_3 : List Tri := sort3 3 1 5 :: search_6_5

theorem search_6_5_3_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      9 (search_6_5_3) = true := by
  decide +kernel

def search_6_5_4 : List Tri := sort3 4 1 5 :: search_6_5

theorem search_6_5_4_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      9 (search_6_5_4) = true := by
  decide +kernel

def search_6_5_7 : List Tri := sort3 7 1 5 :: search_6_5

def search_6_5_7_4 : List Tri := sort3 4 2 3 :: search_6_5_7

theorem search_6_5_7_4_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      8 (search_6_5_7_4) = true := by
  decide +kernel

def search_6_5_7_5 : List Tri := sort3 5 2 3 :: search_6_5_7

theorem search_6_5_7_5_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      8 (search_6_5_7_5) = true := by
  decide +kernel

def search_6_5_7_6 : List Tri := sort3 6 2 3 :: search_6_5_7

theorem search_6_5_7_6_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      8 (search_6_5_7_6) = true := by
  decide +kernel

def search_6_5_7_7 : List Tri := sort3 7 2 3 :: search_6_5_7

theorem search_6_5_7_7_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      8 (search_6_5_7_7) = true := by
  decide +kernel

theorem search_6_5_7_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      9 (search_6_5_7) = true := by
  refine checkL_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_5_7_4_checked
  · exact fun _ => search_6_5_7_5_checked
  · exact fun _ => search_6_5_7_6_checked
  · exact fun _ => search_6_5_7_7_checked

theorem search_6_5_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      10 (search_6_5) = true := by
  refine checkL_succ_of_children (edge := (1, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_5_3_checked
  · exact fun _ => search_6_5_4_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_5_7_checked

def search_6_7 : List Tri := sort3 7 1 6 :: search_6

def search_6_7_4 : List Tri := sort3 4 2 3 :: search_6_7

theorem search_6_7_4_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      9 (search_6_7_4) = true := by
  decide +kernel

def search_6_7_5 : List Tri := sort3 5 2 3 :: search_6_7

theorem search_6_7_5_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      9 (search_6_7_5) = true := by
  decide +kernel

def search_6_7_6 : List Tri := sort3 6 2 3 :: search_6_7

def search_6_7_6_1 : List Tri := sort3 1 3 4 :: search_6_7_6

theorem search_6_7_6_1_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      8 (search_6_7_6_1) = true := by
  decide +kernel

def search_6_7_6_5 : List Tri := sort3 5 3 4 :: search_6_7_6

theorem search_6_7_6_5_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      8 (search_6_7_6_5) = true := by
  decide +kernel

def search_6_7_6_6 : List Tri := sort3 6 3 4 :: search_6_7_6

theorem search_6_7_6_6_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      8 (search_6_7_6_6) = true := by
  decide +kernel

def search_6_7_6_7 : List Tri := sort3 7 3 4 :: search_6_7_6

theorem search_6_7_6_7_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      8 (search_6_7_6_7) = true := by
  decide +kernel

theorem search_6_7_6_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      9 (search_6_7_6) = true := by
  refine checkL_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_7_6_1_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_7_6_5_checked
  · exact fun _ => search_6_7_6_6_checked
  · exact fun _ => search_6_7_6_7_checked

def search_6_7_7 : List Tri := sort3 7 2 3 :: search_6_7

theorem search_6_7_7_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      9 (search_6_7_7) = true := by
  decide +kernel

theorem search_6_7_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      10 (search_6_7) = true := by
  refine checkL_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_7_4_checked
  · exact fun _ => search_6_7_5_checked
  · exact fun _ => search_6_7_6_checked
  · exact fun _ => search_6_7_7_checked

theorem search_6_checked :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      11 (search_6) = true := by
  refine checkL_succ_of_children (edge := (1, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_3_checked
  · exact fun _ => search_6_4_checked
  · exact fun _ => search_6_5_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_6_7_checked

end Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree7
