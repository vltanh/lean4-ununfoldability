module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part84

open CellComplex

def rows0 : List Attachment := [
  (2688, 2688, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2689, 2689, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2690, 2690, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2691, 2691, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2692, 2692, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2693, 2693, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2694, 2694, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2695, 2695, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (2696, 2696, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2697, 2697, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2698, 2698, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2699, 2699, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2700, 2700, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2701, 2701, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2702, 2702, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2703, 2703, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (2704, 2704, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2705, 2705, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2706, 2706, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2707, 2707, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2708, 2708, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2709, 2709, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2710, 2710, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2711, 2711, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (2712, 2712, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2713, 2713, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2714, 2714, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2715, 2715, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2716, 2716, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2717, 2717, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2718, 2718, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2719, 2719, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows3_checked : ∀ row ∈ rows3, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows : List Attachment :=
  rows0 ++ (
  rows1 ++ (
  rows2 ++ (
  rows3)))

theorem rows_checked : ∀ row ∈ rows, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  unfold rows
  refine List.forall_mem_append.mpr ⟨rows0_checked, ?_⟩
  refine List.forall_mem_append.mpr ⟨rows1_checked, ?_⟩
  refine List.forall_mem_append.mpr ⟨rows2_checked, ?_⟩
  exact rows3_checked

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part84
