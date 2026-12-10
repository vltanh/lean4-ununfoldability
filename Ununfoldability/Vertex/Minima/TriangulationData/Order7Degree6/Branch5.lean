module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree6.Witnesses

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree6

open TriangulationSearch

def search_5 : TriangulationSearch.Complex := insert {5, 1, 2} (fan 6)

def search_5_3 : TriangulationSearch.Complex := insert {3, 1, 5} (search_5)

theorem search_5_3_checked :
    check 7 6 (fan 6) (accept targets witnesses 7)
      8 (search_5_3) = true := by
  decide +kernel

def search_5_4 : TriangulationSearch.Complex := insert {4, 1, 5} (search_5)

theorem search_5_4_checked :
    check 7 6 (fan 6) (accept targets witnesses 7)
      8 (search_5_4) = true := by
  decide +kernel

def search_5_6 : TriangulationSearch.Complex := insert {6, 1, 5} (search_5)

theorem search_5_6_checked :
    check 7 6 (fan 6) (accept targets witnesses 7)
      8 (search_5_6) = true := by
  decide +kernel

theorem search_5_checked :
    check 7 6 (fan 6) (accept targets witnesses 7)
      9 (search_5) = true := by
  refine check_succ_of_children (edge := (1, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 7 6 (fan 6) (search_5) {0, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 7 6 (fan 6) (search_5) {1, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 7 6 (fan 6) (search_5) {2, 1, 5}) h).elim
  · exact fun _ => search_5_3_checked
  · exact fun _ => search_5_4_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 7 6 (fan 6) (search_5) {5, 1, 5}) h).elim
  · exact fun _ => search_5_6_checked

end Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree6
