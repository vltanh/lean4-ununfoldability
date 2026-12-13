module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree7.Witnesses
public import Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree7.Branch3
public import Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree7.Branch4
public import Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree7.Branch5
public import Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree7.Branch6
public import Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree7.Branch7

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree7

open TriangulationSearch

theorem search_checkedL :
    checkL 8 7 (fanL 7) (acceptL targets witnesses hints 8)
      12 (fanL 7) = true := by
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

theorem search_checked :
    check 8 7 (fan 7) (accept targets witnesses 8) 12 (fan 7) = true := by
  have h := checkL_sound (accept := accept targets witnesses 8) (by decide +kernel)
    (fun _ hl h => acceptL_sound hl h) 12 (fanL 7) (by decide +kernel)
    search_checkedL
  rwa [decodeC_fanL] at h

end Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree7
