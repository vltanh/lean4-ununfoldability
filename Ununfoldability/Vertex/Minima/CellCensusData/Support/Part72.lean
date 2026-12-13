module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part72

open CellComplex

def rows0 : List Attachment := [
  (2304, 2304, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2305, 2305, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2306, 2306, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2307, 2307, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2308, 2308, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2309, 2309, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2310, 2310, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2311, 2311, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (2312, 2312, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2313, 2313, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2314, 2314, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2315, 2315, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2316, 2316, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2317, 2317, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2318, 2318, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2319, 2319, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (2320, 2320, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2321, 2321, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2322, 2322, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2323, 2323, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2324, 2324, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2325, 2325, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2326, 2326, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2327, 2327, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (2328, 2328, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2329, 2329, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2330, 2330, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2331, 2331, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2332, 2332, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2333, 2333, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2334, 2334, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2335, 2335, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part72
