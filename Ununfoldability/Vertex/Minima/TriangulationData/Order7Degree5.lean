module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree5.Witnesses
public import Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree5.Branch3
public import Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree5.Branch4
public import Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree5.Branch5
public import Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree5.Branch6

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree5

open TriangulationSearch

theorem search_checkedL :
    checkL 7 5 (fanL 5) (acceptL targets witnesses hints 7)
      10 (fanL 5) = true := by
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

theorem search_checked :
    check 7 5 (fan 5) (accept targets witnesses 7) 10 (fan 5) = true := by
  have h := checkL_sound (accept := accept targets witnesses 7) (by decide +kernel)
    (fun _ hl h => acceptL_sound hl h) 10 (fanL 5) (by decide +kernel)
    search_checkedL
  rwa [decodeC_fanL] at h

end Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree5
