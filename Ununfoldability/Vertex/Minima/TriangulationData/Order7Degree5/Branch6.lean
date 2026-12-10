module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree5.Witnesses

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree5

open TriangulationSearch

def search_6 : TriangulationSearch.Complex := insert {6, 1, 2} (fan 5)

def search_6_3 : TriangulationSearch.Complex := insert {3, 1, 5} (search_6)

theorem search_6_3_checked :
    check 7 5 (fan 5) (accept targets witnesses 7)
      8 (search_6_3) = true := by
  decide +kernel

def search_6_4 : TriangulationSearch.Complex := insert {4, 1, 5} (search_6)

theorem search_6_4_checked :
    check 7 5 (fan 5) (accept targets witnesses 7)
      8 (search_6_4) = true := by
  decide +kernel

def search_6_6 : TriangulationSearch.Complex := insert {6, 1, 5} (search_6)

theorem search_6_6_checked :
    check 7 5 (fan 5) (accept targets witnesses 7)
      8 (search_6_6) = true := by
  decide +kernel

theorem search_6_checked :
    check 7 5 (fan 5) (accept targets witnesses 7)
      9 (search_6) = true := by
  refine check_succ_of_children (edge := (1, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 7 5 (fan 5) (search_6) {0, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 7 5 (fan 5) (search_6) {1, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 7 5 (fan 5) (search_6) {2, 1, 5}) h).elim
  · exact fun _ => search_6_3_checked
  · exact fun _ => search_6_4_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 7 5 (fan 5) (search_6) {5, 1, 5}) h).elim
  · exact fun _ => search_6_6_checked

end Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree5
