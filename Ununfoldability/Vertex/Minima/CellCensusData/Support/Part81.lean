module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part81

open CellComplex

def rows0 : List Attachment := [
  (2592, 2592, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2593, 2593, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2594, 2594, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2595, 2595, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2596, 2596, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2597, 2597, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2598, 2598, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2599, 2599, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (2600, 2600, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2601, 2601, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2602, 2602, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2603, 2603, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2604, 2604, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2605, 2605, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2606, 2606, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2607, 2607, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (2608, 2608, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2609, 2609, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2610, 2610, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2611, 2611, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2612, 2612, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2613, 2613, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2614, 2614, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2615, 2615, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (2616, 2616, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2617, 2617, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2618, 2618, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2619, 2619, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2620, 2620, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2621, 2621, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2622, 2622, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2623, 2623, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part81
