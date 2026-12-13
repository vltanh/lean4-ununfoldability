module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part68

open CellComplex

def rows0 : List Attachment := [
  (2176, 2176, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2177, 2177, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2178, 2178, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2179, 2179, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2180, 2180, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2181, 2181, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2182, 2182, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2183, 2183, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (2184, 2184, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2185, 2185, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2186, 2186, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2187, 2187, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2188, 2188, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2189, 2189, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2190, 2190, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2191, 2191, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (2192, 2192, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2193, 2193, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2194, 2194, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2195, 2195, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2196, 2196, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2197, 2197, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2198, 2198, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2199, 2199, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (2200, 2200, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2201, 2201, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2202, 2202, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2203, 2203, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2204, 2204, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2205, 2205, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2206, 2206, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2207, 2207, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part68
