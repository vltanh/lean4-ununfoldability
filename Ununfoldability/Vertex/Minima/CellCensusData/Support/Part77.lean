module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part77

open CellComplex

def rows0 : List Attachment := [
  (2464, 2464, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2465, 2465, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2466, 2466, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2467, 2467, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2468, 2468, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2469, 2469, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2470, 2470, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2471, 2471, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (2472, 2472, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2473, 2473, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2474, 2474, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2475, 2475, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2476, 2476, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2477, 2477, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2478, 2478, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2479, 2479, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (2480, 2480, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2481, 2481, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2482, 2482, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2483, 2483, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2484, 2484, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2485, 2485, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2486, 2486, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2487, 2487, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (2488, 2488, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2489, 2489, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2490, 2490, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2491, 2491, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2492, 2492, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2493, 2493, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2494, 2494, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2495, 2495, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part77
