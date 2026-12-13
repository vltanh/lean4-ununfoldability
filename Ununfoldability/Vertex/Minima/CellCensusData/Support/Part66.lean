module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part66

open CellComplex

def rows0 : List Attachment := [
  (2112, 2112, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2113, 2113, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2114, 2114, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2115, 2115, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2116, 2116, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2117, 2117, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2118, 2118, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2119, 2119, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (2120, 2120, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2121, 2121, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2122, 2122, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2123, 2123, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2124, 2124, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2125, 2125, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2126, 2126, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2127, 2127, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (2128, 2128, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2129, 2129, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2130, 2130, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2131, 2131, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2132, 2132, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2133, 2133, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2134, 2134, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2135, 2135, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (2136, 2136, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2137, 2137, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2138, 2138, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2139, 2139, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2140, 2140, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2141, 2141, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2142, 2142, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2143, 2143, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part66
