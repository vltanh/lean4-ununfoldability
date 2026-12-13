module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part71

open CellComplex

def rows0 : List Attachment := [
  (2272, 2272, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2273, 2273, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2274, 2274, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2275, 2275, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2276, 2276, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2277, 2277, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2278, 2278, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2279, 2279, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (2280, 2280, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2281, 2281, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2282, 2282, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2283, 2283, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2284, 2284, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2285, 2285, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2286, 2286, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2287, 2287, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (2288, 2288, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2289, 2289, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2290, 2290, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2291, 2291, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2292, 2292, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2293, 2293, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2294, 2294, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2295, 2295, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (2296, 2296, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2297, 2297, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2298, 2298, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2299, 2299, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2300, 2300, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2301, 2301, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2302, 2302, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2303, 2303, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part71
