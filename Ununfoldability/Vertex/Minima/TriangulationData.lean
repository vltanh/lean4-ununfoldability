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

/-! Exhaustive normalized triangulations of orders four through nine. -/

namespace Ununfoldability.Vertex.Minima.TriangulationData

open TriangulationSearch

def witnesses : List LeafWitness :=
  Order4Degree3.witnesses ++ (
  Order5Degree4.witnesses ++ (
  Order6Degree4.witnesses ++ (
  Order6Degree5.witnesses ++ (
  Order7Degree5.witnesses ++ (
  Order7Degree6.witnesses ++ (
  Order8Degree5.witnesses ++ (
  Order8Degree6.witnesses ++ (
  Order8Degree7.witnesses ++ (
  Order9Degree5.witnesses ++ (
  Order9Degree6.witnesses ++ (
  Order9Degree7.witnesses ++ (
  Order9Degree8.witnesses))))))))))))

private def censusOrder (n d : Nat) : Prop :=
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
    (n = 9 ∧ d = 8)

private instance (n d : Nat) : Decidable (censusOrder n d) := by
  unfold censusOrder
  infer_instance

private theorem census_orders {n d : Nat} (hn : 4 ≤ n) (hn' : n ≤ 9)
    (hd : d < n) (hmax : 6 * n - 12 ≤ n * d) : censusOrder n d := by
  have h : ∀ n ∈ List.range 10, ∀ d ∈ List.range 9,
      4 ≤ n → d < n → 6 * n - 12 ≤ n * d → censusOrder n d := by
    decide +kernel
  exact h n (List.mem_range.mpr (by omega)) d (List.mem_range.mpr (by omega)) hn hd hmax

theorem normalized_census {n d : Nat} {T : TriangulationSearch.Complex}
    (hn : 4 ≤ n) (hn' : n ≤ 9) (hd : d < n)
    (hmax : 6 * n - 12 ≤ n * d)
    (hseed : fan d ⊆ T) (hvalid : PartialValid n d (fan d) T)
    (hclosed : ∀ e ∈ allEdges n, edgeCount T e = 0 ∨ edgeCount T e = 2)
    (hdual : DualConnected n T) (hsize : T.card = 2 * n - 4)
    (hlinks : CyclicLinks n T) :
    ∃ w ∈ witnesses, w.vertices = n ∧ w.source = T ∧ ValidWitness targets w := by
  rcases census_orders hn hn' hd hmax with h | h | h | h | h | h | h | h | h | h | h | h | h
  · rcases h with ⟨rfl, rfl⟩
    obtain ⟨w, hw, hn, hs, hv⟩ := checked_normalized_target
      (by decide : 0 < 3) hseed hvalid hclosed hdual hsize hlinks Order4Degree3.search_checked
    refine ⟨w, ?_, hn, hs, hv⟩
    unfold witnesses
    exact List.mem_append_left _ hw
  · rcases h with ⟨rfl, rfl⟩
    obtain ⟨w, hw, hn, hs, hv⟩ := checked_normalized_target
      (by decide : 0 < 4) hseed hvalid hclosed hdual hsize hlinks Order5Degree4.search_checked
    refine ⟨w, ?_, hn, hs, hv⟩
    unfold witnesses
    apply List.mem_append_right _
    exact List.mem_append_left _ hw
  · rcases h with ⟨rfl, rfl⟩
    obtain ⟨w, hw, hn, hs, hv⟩ := checked_normalized_target
      (by decide : 0 < 4) hseed hvalid hclosed hdual hsize hlinks Order6Degree4.search_checked
    refine ⟨w, ?_, hn, hs, hv⟩
    unfold witnesses
    apply List.mem_append_right _
    apply List.mem_append_right _
    exact List.mem_append_left _ hw
  · rcases h with ⟨rfl, rfl⟩
    obtain ⟨w, hw, hn, hs, hv⟩ := checked_normalized_target
      (by decide : 0 < 5) hseed hvalid hclosed hdual hsize hlinks Order6Degree5.search_checked
    refine ⟨w, ?_, hn, hs, hv⟩
    unfold witnesses
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    exact List.mem_append_left _ hw
  · rcases h with ⟨rfl, rfl⟩
    obtain ⟨w, hw, hn, hs, hv⟩ := checked_normalized_target
      (by decide : 0 < 5) hseed hvalid hclosed hdual hsize hlinks Order7Degree5.search_checked
    refine ⟨w, ?_, hn, hs, hv⟩
    unfold witnesses
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    exact List.mem_append_left _ hw
  · rcases h with ⟨rfl, rfl⟩
    obtain ⟨w, hw, hn, hs, hv⟩ := checked_normalized_target
      (by decide : 0 < 6) hseed hvalid hclosed hdual hsize hlinks Order7Degree6.search_checked
    refine ⟨w, ?_, hn, hs, hv⟩
    unfold witnesses
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    exact List.mem_append_left _ hw
  · rcases h with ⟨rfl, rfl⟩
    obtain ⟨w, hw, hn, hs, hv⟩ := checked_normalized_target
      (by decide : 0 < 5) hseed hvalid hclosed hdual hsize hlinks Order8Degree5.search_checked
    refine ⟨w, ?_, hn, hs, hv⟩
    unfold witnesses
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    exact List.mem_append_left _ hw
  · rcases h with ⟨rfl, rfl⟩
    obtain ⟨w, hw, hn, hs, hv⟩ := checked_normalized_target
      (by decide : 0 < 6) hseed hvalid hclosed hdual hsize hlinks Order8Degree6.search_checked
    refine ⟨w, ?_, hn, hs, hv⟩
    unfold witnesses
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    exact List.mem_append_left _ hw
  · rcases h with ⟨rfl, rfl⟩
    obtain ⟨w, hw, hn, hs, hv⟩ := checked_normalized_target
      (by decide : 0 < 7) hseed hvalid hclosed hdual hsize hlinks Order8Degree7.search_checked
    refine ⟨w, ?_, hn, hs, hv⟩
    unfold witnesses
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    exact List.mem_append_left _ hw
  · rcases h with ⟨rfl, rfl⟩
    obtain ⟨w, hw, hn, hs, hv⟩ := checked_normalized_target
      (by decide : 0 < 5) hseed hvalid hclosed hdual hsize hlinks Order9Degree5.search_checked
    refine ⟨w, ?_, hn, hs, hv⟩
    unfold witnesses
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    exact List.mem_append_left _ hw
  · rcases h with ⟨rfl, rfl⟩
    obtain ⟨w, hw, hn, hs, hv⟩ := checked_normalized_target
      (by decide : 0 < 6) hseed hvalid hclosed hdual hsize hlinks Order9Degree6.search_checked
    refine ⟨w, ?_, hn, hs, hv⟩
    unfold witnesses
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    exact List.mem_append_left _ hw
  · rcases h with ⟨rfl, rfl⟩
    obtain ⟨w, hw, hn, hs, hv⟩ := checked_normalized_target
      (by decide : 0 < 7) hseed hvalid hclosed hdual hsize hlinks Order9Degree7.search_checked
    refine ⟨w, ?_, hn, hs, hv⟩
    unfold witnesses
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    exact List.mem_append_left _ hw
  · rcases h with ⟨rfl, rfl⟩
    obtain ⟨w, hw, hn, hs, hv⟩ := checked_normalized_target
      (by decide : 0 < 8) hseed hvalid hclosed hdual hsize hlinks Order9Degree8.search_checked
    refine ⟨w, ?_, hn, hs, hv⟩
    unfold witnesses
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    apply List.mem_append_right _
    exact hw

end Ununfoldability.Vertex.Minima.TriangulationData
