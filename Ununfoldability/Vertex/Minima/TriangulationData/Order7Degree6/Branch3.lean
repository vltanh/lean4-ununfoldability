module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree6.Witnesses

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree6

open TriangulationSearch

def search_3 : TriangulationSearch.Complex := insert {3, 1, 2} (fan 6)

def search_3_4 : TriangulationSearch.Complex := insert {4, 1, 3} (search_3)

theorem search_3_4_checked :
    check 7 6 (fan 6) (accept targets witnesses 7)
      8 (search_3_4) = true := by
  decide +kernel

def search_3_5 : TriangulationSearch.Complex := insert {5, 1, 3} (search_3)

theorem search_3_5_checked :
    check 7 6 (fan 6) (accept targets witnesses 7)
      8 (search_3_5) = true := by
  decide +kernel

def search_3_6 : TriangulationSearch.Complex := insert {6, 1, 3} (search_3)

theorem search_3_6_checked :
    check 7 6 (fan 6) (accept targets witnesses 7)
      8 (search_3_6) = true := by
  decide +kernel

theorem search_3_checked :
    check 7 6 (fan 6) (accept targets witnesses 7)
      9 (search_3) = true := by
  refine check_succ_of_children (edge := (1, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 7 6 (fan 6) (search_3) {0, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 7 6 (fan 6) (search_3) {1, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 7 6 (fan 6) (search_3) {2, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 7 6 (fan 6) (search_3) {3, 1, 3}) h).elim
  · exact fun _ => search_3_4_checked
  · exact fun _ => search_3_5_checked
  · exact fun _ => search_3_6_checked

end Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree6
