module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree6.Witnesses

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree6

open TriangulationSearch

def search_4 : TriangulationSearch.Complex := insert {4, 1, 2} (fan 6)

def search_4_3 : TriangulationSearch.Complex := insert {3, 1, 4} (search_4)

theorem search_4_3_checked :
    check 7 6 (fan 6) (accept targets witnesses 7)
      8 (search_4_3) = true := by
  decide +kernel

def search_4_5 : TriangulationSearch.Complex := insert {5, 1, 4} (search_4)

theorem search_4_5_checked :
    check 7 6 (fan 6) (accept targets witnesses 7)
      8 (search_4_5) = true := by
  decide +kernel

def search_4_6 : TriangulationSearch.Complex := insert {6, 1, 4} (search_4)

theorem search_4_6_checked :
    check 7 6 (fan 6) (accept targets witnesses 7)
      8 (search_4_6) = true := by
  decide +kernel

theorem search_4_checked :
    check 7 6 (fan 6) (accept targets witnesses 7)
      9 (search_4) = true := by
  refine check_succ_of_children (edge := (1, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 7 6 (fan 6) (search_4) {0, 1, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 7 6 (fan 6) (search_4) {1, 1, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 7 6 (fan 6) (search_4) {2, 1, 4}) h).elim
  · exact fun _ => search_4_3_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 7 6 (fan 6) (search_4) {4, 1, 4}) h).elim
  · exact fun _ => search_4_5_checked
  · exact fun _ => search_4_6_checked

end Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree6
