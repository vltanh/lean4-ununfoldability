module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part79

open CellComplex

def rows0 : List Attachment := [
  (2528, 2528, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2529, 2529, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2530, 2530, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2531, 2531, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2532, 2532, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2533, 2533, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2534, 2534, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2535, 2535, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (2536, 2536, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2537, 2537, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2538, 2538, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2539, 2539, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2540, 2540, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2541, 2541, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2542, 2542, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2543, 2543, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (2544, 2544, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2545, 2545, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2546, 2546, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2547, 2547, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2548, 2548, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2549, 2549, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2550, 2550, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2551, 2551, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (2552, 2552, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2553, 2553, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2554, 2554, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2555, 2555, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2556, 2556, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2557, 2557, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2558, 2558, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2559, 2559, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part79
