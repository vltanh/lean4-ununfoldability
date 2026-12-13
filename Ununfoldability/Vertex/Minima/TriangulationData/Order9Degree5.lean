module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree5.Witnesses
public import Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree5.Branch3
public import Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree5.Branch4
public import Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree5.Branch5
public import Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree5.Branch6
public import Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree5.Branch7
public import Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree5.Branch8

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree5

open TriangulationSearch

theorem search_checkedL :
    checkL 9 5 (fanL 5) (acceptL targets witnesses hints 9)
      14 (fanL 5) = true := by
  refine checkL_succ_of_children (edge := (1, 2)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun h => absurd h (by decide +kernel)
  · exact fun _ => search_3_checked
  · exact fun _ => search_4_checked
  · exact fun _ => search_5_checked
  · exact fun _ => search_6_checked
  · exact fun _ => search_7_checked
  · exact fun _ => search_8_checked

theorem search_checked :
    check 9 5 (fan 5) (accept targets witnesses 9) 14 (fan 5) = true := by
  have h := checkL_sound (accept := accept targets witnesses 9) (by decide +kernel)
    (fun _ hl h => acceptL_sound hl h) 14 (fanL 5) (by decide +kernel)
    search_checkedL
  rwa [decodeC_fanL] at h

end Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree5
