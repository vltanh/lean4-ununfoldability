module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part75

open CellComplex

def rows0 : List Attachment := [
  (2400, 2400, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2401, 2401, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2402, 2402, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2403, 2403, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2404, 2404, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2405, 2405, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2406, 2406, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2407, 2407, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (2408, 2408, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2409, 2409, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2410, 2410, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2411, 2411, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2412, 2412, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2413, 2413, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2414, 2414, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2415, 2415, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (2416, 2416, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2417, 2417, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2418, 2418, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2419, 2419, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2420, 2420, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2421, 2421, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2422, 2422, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2423, 2423, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (2424, 2424, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2425, 2425, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2426, 2426, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2427, 2427, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2428, 2428, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2429, 2429, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2430, 2430, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2431, 2431, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part75
