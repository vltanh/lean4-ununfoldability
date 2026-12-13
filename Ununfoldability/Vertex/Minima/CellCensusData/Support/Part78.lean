module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part78

open CellComplex

def rows0 : List Attachment := [
  (2496, 2496, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2497, 2497, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2498, 2498, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2499, 2499, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2500, 2500, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2501, 2501, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2502, 2502, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2503, 2503, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (2504, 2504, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2505, 2505, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2506, 2506, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2507, 2507, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2508, 2508, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2509, 2509, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2510, 2510, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2511, 2511, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (2512, 2512, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2513, 2513, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2514, 2514, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2515, 2515, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2516, 2516, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2517, 2517, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2518, 2518, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2519, 2519, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (2520, 2520, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2521, 2521, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2522, 2522, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2523, 2523, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2524, 2524, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2525, 2525, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2526, 2526, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2527, 2527, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part78
