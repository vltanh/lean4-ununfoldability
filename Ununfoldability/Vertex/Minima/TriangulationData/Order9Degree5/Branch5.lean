module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree5.Witnesses

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree5

open TriangulationSearch

def search_5 : List Tri := sort3 5 1 2 :: (fanL 5)

def search_5_4 : List Tri := sort3 4 2 3 :: search_5

theorem search_5_4_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      12 (search_5_4) = true := by
  decide +kernel

def search_5_5 : List Tri := sort3 5 2 3 :: search_5

theorem search_5_5_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      12 (search_5_5) = true := by
  decide +kernel

def search_5_6 : List Tri := sort3 6 2 3 :: search_5

def search_5_6_6 : List Tri := sort3 6 2 5 :: search_5_6

theorem search_5_6_6_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      11 (search_5_6_6) = true := by
  decide +kernel

theorem search_5_6_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      12 (search_5_6) = true := by
  refine checkL_succ_of_children (edge := (2, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_5_6_6_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)

def search_5_7 : List Tri := sort3 7 2 3 :: search_5

def search_5_7_7 : List Tri := sort3 7 2 5 :: search_5_7

theorem search_5_7_7_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      11 (search_5_7_7) = true := by
  decide +kernel

theorem search_5_7_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      12 (search_5_7) = true := by
  refine checkL_succ_of_children (edge := (2, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_5_7_7_checked
  · exact fun h => absurd h (by decide +kernel)

def search_5_8 : List Tri := sort3 8 2 3 :: search_5

def search_5_8_8 : List Tri := sort3 8 2 5 :: search_5_8

theorem search_5_8_8_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      11 (search_5_8_8) = true := by
  decide +kernel

theorem search_5_8_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      12 (search_5_8) = true := by
  refine checkL_succ_of_children (edge := (2, 5)) (by decide +kernel) ?_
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
  · exact fun _ => search_5_8_8_checked

theorem search_5_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      13 (search_5) = true := by
  refine checkL_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_5_4_checked
  · exact fun _ => search_5_5_checked
  · exact fun _ => search_5_6_checked
  · exact fun _ => search_5_7_checked
  · exact fun _ => search_5_8_checked

end Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree5
