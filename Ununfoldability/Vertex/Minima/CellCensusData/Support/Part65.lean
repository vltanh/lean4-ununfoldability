module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part65

open CellComplex

def rows0 : List Attachment := [
  (2080, 2080, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2081, 2081, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2082, 2082, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2083, 2083, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2084, 2084, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2085, 2085, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2086, 2086, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2087, 2087, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (2088, 2088, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2089, 2089, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2090, 2090, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2091, 2091, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2092, 2092, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2093, 2093, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2094, 2094, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2095, 2095, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (2096, 2096, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2097, 2097, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2098, 2098, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2099, 2099, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2100, 2100, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2101, 2101, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2102, 2102, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2103, 2103, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (2104, 2104, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2105, 2105, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2106, 2106, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2107, 2107, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2108, 2108, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2109, 2109, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2110, 2110, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2111, 2111, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part65
