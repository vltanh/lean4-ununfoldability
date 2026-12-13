module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part70

open CellComplex

def rows0 : List Attachment := [
  (2240, 2240, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2241, 2241, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2242, 2242, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2243, 2243, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2244, 2244, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2245, 2245, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2246, 2246, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2247, 2247, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (2248, 2248, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2249, 2249, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2250, 2250, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2251, 2251, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2252, 2252, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2253, 2253, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2254, 2254, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2255, 2255, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (2256, 2256, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2257, 2257, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2258, 2258, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2259, 2259, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2260, 2260, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2261, 2261, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2262, 2262, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2263, 2263, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (2264, 2264, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2265, 2265, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2266, 2266, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2267, 2267, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2268, 2268, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2269, 2269, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2270, 2270, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2271, 2271, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part70
