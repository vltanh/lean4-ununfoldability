module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree6.Witnesses
public import Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree6.Branch3
public import Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree6.Branch4
public import Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree6.Branch5
public import Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree6.Branch6

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree6

open TriangulationSearch

theorem search_checked :
    check 7 6 (fan 6) (accept targets witnesses 7)
      10 (fan 6) = true := by
  refine check_succ_of_children (edge := (1, 2)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 7 6 (fan 6) (fan 6) {0, 1, 2}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 7 6 (fan 6) (fan 6) {1, 1, 2}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 7 6 (fan 6) (fan 6) {2, 1, 2}) h).elim
  · exact fun _ => search_3_checked
  · exact fun _ => search_4_checked
  · exact fun _ => search_5_checked
  · exact fun _ => search_6_checked

end Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree6
