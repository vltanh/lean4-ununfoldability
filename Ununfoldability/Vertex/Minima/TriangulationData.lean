module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order4Degree3
public import Ununfoldability.Vertex.Minima.TriangulationData.Order5Degree4
public import Ununfoldability.Vertex.Minima.TriangulationData.Order6Degree4
public import Ununfoldability.Vertex.Minima.TriangulationData.Order6Degree5
public import Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree5
public import Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree6
public import Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree5
public import Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree6
public import Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree7
public import Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree5
public import Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree6
public import Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree7
public import Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree8

@[expose] public section

/-! Exhaustive normalized triangulations of orders four through nine.
This theorem still exposes the ordinary normalized-triangulation properties;
it does not assume membership in the table. Uncompiled draft. -/

namespace Ununfoldability.Vertex.Minima.TriangulationData

open TriangulationSearch

def witnesses : List LeafWitness :=
  Order4Degree3.witnesses ++
  Order5Degree4.witnesses ++
  Order6Degree4.witnesses ++
  Order6Degree5.witnesses ++
  Order7Degree5.witnesses ++
  Order7Degree6.witnesses ++
  Order8Degree5.witnesses ++
  Order8Degree6.witnesses ++
  Order8Degree7.witnesses ++
  Order9Degree5.witnesses ++
  Order9Degree6.witnesses ++
  Order9Degree7.witnesses ++
  Order9Degree8.witnesses

theorem normalized_census {n d : Nat} {T : Complex}
    (hn : 4 ≤ n) (hn' : n ≤ 9) (hd : d < n)
    (hmax : 6 * n - 12 ≤ n * d)
    (hseed : fan d ⊆ T) (hvalid : PartialValid n d (fan d) T)
    (hclosed : ∀ e ∈ allEdges n, edgeCount T e = 0 ∨ edgeCount T e = 2)
    (hdual : DualConnected n T) (hsize : T.card = 2 * n - 4)
    (hlinks : CyclicLinks n T) :
    ∃ w ∈ witnesses, w.vertices = n ∧ w.source = T ∧ ValidWitness targets w := by
  have hcases :
      (n = 4 ∧ d = 3) ∨
      (n = 5 ∧ d = 4) ∨
      (n = 6 ∧ d = 4) ∨
      (n = 6 ∧ d = 5) ∨
      (n = 7 ∧ d = 5) ∨
      (n = 7 ∧ d = 6) ∨
      (n = 8 ∧ d = 5) ∨
      (n = 8 ∧ d = 6) ∨
      (n = 8 ∧ d = 7) ∨
      (n = 9 ∧ d = 5) ∨
      (n = 9 ∧ d = 6) ∨
      (n = 9 ∧ d = 7) ∨
      (n = 9 ∧ d = 8) := by
    interval_cases n <;> norm_num at hmax <;> omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h
  · rcases h with ⟨rfl, rfl⟩
    obtain ⟨w, hw, hn, hs, hv⟩ := checked_normalized_target
      (by omega : 0 < 3) hseed hvalid hclosed hdual hsize hlinks Order4Degree3.search_checked
    exact ⟨w, by simp only [witnesses, List.mem_append]; tauto, hn, hs, hv⟩
  · rcases h with ⟨rfl, rfl⟩
    obtain ⟨w, hw, hn, hs, hv⟩ := checked_normalized_target
      (by omega : 0 < 4) hseed hvalid hclosed hdual hsize hlinks Order5Degree4.search_checked
    exact ⟨w, by simp only [witnesses, List.mem_append]; tauto, hn, hs, hv⟩
  · rcases h with ⟨rfl, rfl⟩
    obtain ⟨w, hw, hn, hs, hv⟩ := checked_normalized_target
      (by omega : 0 < 4) hseed hvalid hclosed hdual hsize hlinks Order6Degree4.search_checked
    exact ⟨w, by simp only [witnesses, List.mem_append]; tauto, hn, hs, hv⟩
  · rcases h with ⟨rfl, rfl⟩
    obtain ⟨w, hw, hn, hs, hv⟩ := checked_normalized_target
      (by omega : 0 < 5) hseed hvalid hclosed hdual hsize hlinks Order6Degree5.search_checked
    exact ⟨w, by simp only [witnesses, List.mem_append]; tauto, hn, hs, hv⟩
  · rcases h with ⟨rfl, rfl⟩
    obtain ⟨w, hw, hn, hs, hv⟩ := checked_normalized_target
      (by omega : 0 < 5) hseed hvalid hclosed hdual hsize hlinks Order7Degree5.search_checked
    exact ⟨w, by simp only [witnesses, List.mem_append]; tauto, hn, hs, hv⟩
  · rcases h with ⟨rfl, rfl⟩
    obtain ⟨w, hw, hn, hs, hv⟩ := checked_normalized_target
      (by omega : 0 < 6) hseed hvalid hclosed hdual hsize hlinks Order7Degree6.search_checked
    exact ⟨w, by simp only [witnesses, List.mem_append]; tauto, hn, hs, hv⟩
  · rcases h with ⟨rfl, rfl⟩
    obtain ⟨w, hw, hn, hs, hv⟩ := checked_normalized_target
      (by omega : 0 < 5) hseed hvalid hclosed hdual hsize hlinks Order8Degree5.search_checked
    exact ⟨w, by simp only [witnesses, List.mem_append]; tauto, hn, hs, hv⟩
  · rcases h with ⟨rfl, rfl⟩
    obtain ⟨w, hw, hn, hs, hv⟩ := checked_normalized_target
      (by omega : 0 < 6) hseed hvalid hclosed hdual hsize hlinks Order8Degree6.search_checked
    exact ⟨w, by simp only [witnesses, List.mem_append]; tauto, hn, hs, hv⟩
  · rcases h with ⟨rfl, rfl⟩
    obtain ⟨w, hw, hn, hs, hv⟩ := checked_normalized_target
      (by omega : 0 < 7) hseed hvalid hclosed hdual hsize hlinks Order8Degree7.search_checked
    exact ⟨w, by simp only [witnesses, List.mem_append]; tauto, hn, hs, hv⟩
  · rcases h with ⟨rfl, rfl⟩
    obtain ⟨w, hw, hn, hs, hv⟩ := checked_normalized_target
      (by omega : 0 < 5) hseed hvalid hclosed hdual hsize hlinks Order9Degree5.search_checked
    exact ⟨w, by simp only [witnesses, List.mem_append]; tauto, hn, hs, hv⟩
  · rcases h with ⟨rfl, rfl⟩
    obtain ⟨w, hw, hn, hs, hv⟩ := checked_normalized_target
      (by omega : 0 < 6) hseed hvalid hclosed hdual hsize hlinks Order9Degree6.search_checked
    exact ⟨w, by simp only [witnesses, List.mem_append]; tauto, hn, hs, hv⟩
  · rcases h with ⟨rfl, rfl⟩
    obtain ⟨w, hw, hn, hs, hv⟩ := checked_normalized_target
      (by omega : 0 < 7) hseed hvalid hclosed hdual hsize hlinks Order9Degree7.search_checked
    exact ⟨w, by simp only [witnesses, List.mem_append]; tauto, hn, hs, hv⟩
  · rcases h with ⟨rfl, rfl⟩
    obtain ⟨w, hw, hn, hs, hv⟩ := checked_normalized_target
      (by omega : 0 < 8) hseed hvalid hclosed hdual hsize hlinks Order9Degree8.search_checked
    exact ⟨w, by simp only [witnesses, List.mem_append]; tauto, hn, hs, hv⟩

end Ununfoldability.Vertex.Minima.TriangulationData
