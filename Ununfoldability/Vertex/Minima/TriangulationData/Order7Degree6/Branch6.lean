module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree6.Witnesses

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree6

open TriangulationSearch

def search_6 : List Tri := sort3 6 1 2 :: (fanL 6)

def search_6_4 : List Tri := sort3 4 2 3 :: search_6

theorem search_6_4_checked :
    checkL 7 6 (fanL 6) (acceptL targets witnesses hints 7)
      8 (search_6_4) = true := by
  decide +kernel

def search_6_5 : List Tri := sort3 5 2 3 :: search_6

theorem search_6_5_checked :
    checkL 7 6 (fanL 6) (acceptL targets witnesses hints 7)
      8 (search_6_5) = true := by
  decide +kernel

def search_6_6 : List Tri := sort3 6 2 3 :: search_6

theorem search_6_6_checked :
    checkL 7 6 (fanL 6) (acceptL targets witnesses hints 7)
      8 (search_6_6) = true := by
  decide +kernel

theorem search_6_checked :
    checkL 7 6 (fanL 6) (acceptL targets witnesses hints 7)
      9 (search_6) = true := by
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

end Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree6
