module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part80

open CellComplex

def rows0 : List Attachment := [
  (2560, 2560, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2561, 2561, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2562, 2562, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2563, 2563, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2564, 2564, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2565, 2565, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2566, 2566, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2567, 2567, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (2568, 2568, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2569, 2569, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2570, 2570, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2571, 2571, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2572, 2572, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2573, 2573, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2574, 2574, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2575, 2575, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (2576, 2576, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2577, 2577, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2578, 2578, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2579, 2579, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2580, 2580, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2581, 2581, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2582, 2582, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2583, 2583, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (2584, 2584, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2585, 2585, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2586, 2586, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2587, 2587, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2588, 2588, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2589, 2589, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2590, 2590, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2591, 2591, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part80
