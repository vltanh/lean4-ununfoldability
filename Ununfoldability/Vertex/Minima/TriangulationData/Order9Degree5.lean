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

theorem search_checkedLF :
    checkLF 9 5 (fanL 5) (acceptL targets witnessesL hints 9)
      14 (fanL 5) = true := by
  exact checkLF_succ_of_kids (edge := (1, 2)) [3, 4, 5, 6, 7, 8] (by decide +kernel)
    (List.forall_mem_cons.mpr ⟨search_3_checked,
      List.forall_mem_cons.mpr ⟨search_4_checked,
      List.forall_mem_cons.mpr ⟨search_5_checked,
      List.forall_mem_cons.mpr ⟨search_6_checked,
      List.forall_mem_cons.mpr ⟨search_7_checked,
      List.forall_mem_cons.mpr ⟨search_8_checked,
      List.forall_mem_nil _⟩⟩⟩⟩⟩⟩)

theorem search_checkedL :
    checkL 9 5 (fanL 5) (acceptL targets witnessesL hints 9)
      14 (fanL 5) = true := by
  rw [← checkLF_eq (by decide)]
  exact search_checkedLF

theorem search_checked :
    check 9 5 (fan 5) (accept targets witnesses 9) 14 (fan 5) = true := by
  have h := checkL_sound (accept := accept targets witnesses 9) (by decide +kernel)
    (fun _ hl h => acceptL_sound hl h) 14 (fanL 5) (by decide +kernel)
    search_checkedL
  rwa [decodeC_fanL] at h

end Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree5
