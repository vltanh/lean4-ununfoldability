module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree5.Witnesses

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree5

open TriangulationSearch

def search_3 : List Tri := sort3 3 1 2 :: (fanL 5)

def search_3_4 : List Tri := sort3 4 1 3 :: search_3

theorem search_3_4_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      12 (search_3_4) = true := by
  decide +kernel

def search_3_5 : List Tri := sort3 5 1 3 :: search_3

theorem search_3_5_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      12 (search_3_5) = true := by
  decide +kernel

def search_3_6 : List Tri := sort3 6 1 3 :: search_3

theorem search_3_6_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      12 (search_3_6) = true := by
  decide +kernel

def search_3_7 : List Tri := sort3 7 1 3 :: search_3

theorem search_3_7_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      12 (search_3_7) = true := by
  decide +kernel

def search_3_8 : List Tri := sort3 8 1 3 :: search_3

theorem search_3_8_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      12 (search_3_8) = true := by
  decide +kernel

theorem search_3_checked :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      13 (search_3) = true := by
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
  · exact fun _ => search_3_8_checked

end Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree5
