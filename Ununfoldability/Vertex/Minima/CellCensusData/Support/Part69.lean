module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part69

open CellComplex

def rows0 : List Attachment := [
  (2208, 2208, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2209, 2209, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2210, 2210, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2211, 2211, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2212, 2212, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2213, 2213, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2214, 2214, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2215, 2215, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (2216, 2216, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2217, 2217, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2218, 2218, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2219, 2219, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2220, 2220, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2221, 2221, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2222, 2222, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2223, 2223, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (2224, 2224, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2225, 2225, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2226, 2226, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2227, 2227, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2228, 2228, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2229, 2229, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2230, 2230, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2231, 2231, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (2232, 2232, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2233, 2233, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2234, 2234, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2235, 2235, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2236, 2236, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2237, 2237, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2238, 2238, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2239, 2239, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part69
