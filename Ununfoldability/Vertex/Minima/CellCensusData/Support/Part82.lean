module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part82

open CellComplex

def rows0 : List Attachment := [
  (2624, 2624, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2625, 2625, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2626, 2626, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2627, 2627, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2628, 2628, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2629, 2629, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2630, 2630, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2631, 2631, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (2632, 2632, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2633, 2633, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2634, 2634, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2635, 2635, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2636, 2636, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2637, 2637, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2638, 2638, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2639, 2639, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (2640, 2640, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2641, 2641, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2642, 2642, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2643, 2643, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2644, 2644, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2645, 2645, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2646, 2646, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2647, 2647, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (2648, 2648, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2649, 2649, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2650, 2650, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2651, 2651, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2652, 2652, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2653, 2653, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2654, 2654, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2655, 2655, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part82
