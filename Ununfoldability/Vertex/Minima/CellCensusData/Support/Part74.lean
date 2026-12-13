module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part74

open CellComplex

def rows0 : List Attachment := [
  (2368, 2368, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2369, 2369, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2370, 2370, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2371, 2371, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2372, 2372, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2373, 2373, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2374, 2374, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2375, 2375, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (2376, 2376, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2377, 2377, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2378, 2378, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2379, 2379, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2380, 2380, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2381, 2381, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2382, 2382, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2383, 2383, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (2384, 2384, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2385, 2385, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2386, 2386, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2387, 2387, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2388, 2388, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2389, 2389, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2390, 2390, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2391, 2391, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (2392, 2392, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2393, 2393, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2394, 2394, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2395, 2395, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2396, 2396, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2397, 2397, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2398, 2398, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2399, 2399, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part74
