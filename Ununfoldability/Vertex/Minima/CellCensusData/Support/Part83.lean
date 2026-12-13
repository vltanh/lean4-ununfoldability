module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part83

open CellComplex

def rows0 : List Attachment := [
  (2656, 2656, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2657, 2657, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2658, 2658, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2659, 2659, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2660, 2660, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2661, 2661, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2662, 2662, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2663, 2663, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (2664, 2664, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2665, 2665, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2666, 2666, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2667, 2667, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2668, 2668, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2669, 2669, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2670, 2670, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2671, 2671, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (2672, 2672, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2673, 2673, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2674, 2674, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2675, 2675, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2676, 2676, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2677, 2677, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2678, 2678, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2679, 2679, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (2680, 2680, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2681, 2681, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2682, 2682, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2683, 2683, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2684, 2684, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2685, 2685, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2686, 2686, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2687, 2687, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part83
