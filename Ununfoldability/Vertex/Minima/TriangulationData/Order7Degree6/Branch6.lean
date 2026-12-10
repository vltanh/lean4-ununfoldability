module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree6.Witnesses

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree6

open TriangulationSearch

def search_6 : TriangulationSearch.Complex := insert {6, 1, 2} (fan 6)

def search_6_4 : TriangulationSearch.Complex := insert {4, 2, 3} (search_6)

theorem search_6_4_checked :
    check 7 6 (fan 6) (accept targets witnesses 7)
      8 (search_6_4) = true := by
  decide +kernel

def search_6_5 : TriangulationSearch.Complex := insert {5, 2, 3} (search_6)

theorem search_6_5_checked :
    check 7 6 (fan 6) (accept targets witnesses 7)
      8 (search_6_5) = true := by
  decide +kernel

def search_6_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_6)

theorem search_6_6_checked :
    check 7 6 (fan 6) (accept targets witnesses 7)
      8 (search_6_6) = true := by
  decide +kernel

theorem search_6_checked :
    check 7 6 (fan 6) (accept targets witnesses 7)
      9 (search_6) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 7 6 (fan 6) (search_6) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 7 6 (fan 6) (search_6) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 7 6 (fan 6) (search_6) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 7 6 (fan 6) (search_6) {3, 2, 3}) h).elim
  · exact fun _ => search_6_4_checked
  · exact fun _ => search_6_5_checked
  · exact fun _ => search_6_6_checked

end Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree6
