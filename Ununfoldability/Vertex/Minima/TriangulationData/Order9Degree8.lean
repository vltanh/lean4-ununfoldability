module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree8.Witnesses
public import Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree8.Branch3
public import Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree8.Branch4
public import Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree8.Branch5
public import Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree8.Branch6
public import Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree8.Branch7
public import Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree8.Branch8

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree8

open TriangulationSearch

theorem search_checked :
    check 9 8 (fan 8) (accept targets witnesses 9)
      14 (fan 8) = true := by
  refine check_succ_of_children (edge := (1, 2)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 8 (fan 8) (fan 8) {0, 1, 2}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 8 (fan 8) (fan 8) {1, 1, 2}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 8 (fan 8) (fan 8) {2, 1, 2}) h).elim
  · exact fun _ => search_3_checked
  · exact fun _ => search_4_checked
  · exact fun _ => search_5_checked
  · exact fun _ => search_6_checked
  · exact fun _ => search_7_checked
  · exact fun _ => search_8_checked

end Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree8
