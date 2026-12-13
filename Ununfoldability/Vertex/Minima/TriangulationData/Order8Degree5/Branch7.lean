module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree5.Witnesses

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree5

open TriangulationSearch

def search_7 : List Tri := sort3 7 1 2 :: (fanL 5)

def search_7_3 : List Tri := sort3 3 1 5 :: search_7

theorem search_7_3_checked :
    checkL 8 5 (fanL 5) (acceptL targets witnesses hints 8)
      10 (search_7_3) = true := by
  decide +kernel

def search_7_4 : List Tri := sort3 4 1 5 :: search_7

theorem search_7_4_checked :
    checkL 8 5 (fanL 5) (acceptL targets witnesses hints 8)
      10 (search_7_4) = true := by
  decide +kernel

def search_7_6 : List Tri := sort3 6 1 5 :: search_7

def search_7_6_7 : List Tri := sort3 7 1 6 :: search_7_6

def search_7_6_7_4 : List Tri := sort3 4 2 3 :: search_7_6_7

theorem search_7_6_7_4_checked :
    checkL 8 5 (fanL 5) (acceptL targets witnesses hints 8)
      8 (search_7_6_7_4) = true := by
  decide +kernel

def search_7_6_7_6 : List Tri := sort3 6 2 3 :: search_7_6_7

theorem search_7_6_7_6_checked :
    checkL 8 5 (fanL 5) (acceptL targets witnesses hints 8)
      8 (search_7_6_7_6) = true := by
  decide +kernel

def search_7_6_7_7 : List Tri := sort3 7 2 3 :: search_7_6_7

theorem search_7_6_7_7_checked :
    checkL 8 5 (fanL 5) (acceptL targets witnesses hints 8)
      8 (search_7_6_7_7) = true := by
  decide +kernel

theorem search_7_6_7_checked :
    checkL 8 5 (fanL 5) (acceptL targets witnesses hints 8)
      9 (search_7_6_7) = true := by
  refine checkL_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_7_6_7_4_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_7_6_7_6_checked
  · exact fun _ => search_7_6_7_7_checked

theorem search_7_6_checked :
    checkL 8 5 (fanL 5) (acceptL targets witnesses hints 8)
      10 (search_7_6) = true := by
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
  · exact fun _ => search_7_6_7_checked

def search_7_7 : List Tri := sort3 7 1 5 :: search_7

def search_7_7_4 : List Tri := sort3 4 2 3 :: search_7_7

theorem search_7_7_4_checked :
    checkL 8 5 (fanL 5) (acceptL targets witnesses hints 8)
      9 (search_7_7_4) = true := by
  decide +kernel

def search_7_7_6 : List Tri := sort3 6 2 3 :: search_7_7

theorem search_7_7_6_checked :
    checkL 8 5 (fanL 5) (acceptL targets witnesses hints 8)
      9 (search_7_7_6) = true := by
  decide +kernel

def search_7_7_7 : List Tri := sort3 7 2 3 :: search_7_7

theorem search_7_7_7_checked :
    checkL 8 5 (fanL 5) (acceptL targets witnesses hints 8)
      9 (search_7_7_7) = true := by
  decide +kernel

theorem search_7_7_checked :
    checkL 8 5 (fanL 5) (acceptL targets witnesses hints 8)
      10 (search_7_7) = true := by
  refine checkL_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_7_7_4_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_7_7_6_checked
  · exact fun _ => search_7_7_7_checked

theorem search_7_checked :
    checkL 8 5 (fanL 5) (acceptL targets witnesses hints 8)
      11 (search_7) = true := by
  refine checkL_succ_of_children (edge := (1, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_7_3_checked
  · exact fun _ => search_7_4_checked
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_7_6_checked
  · exact fun _ => search_7_7_checked

end Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree5
