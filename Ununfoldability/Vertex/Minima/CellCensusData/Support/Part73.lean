module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part73

open CellComplex

def rows0 : List Attachment := [
  (2336, 2336, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2337, 2337, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2338, 2338, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2339, 2339, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2340, 2340, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2341, 2341, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2342, 2342, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2343, 2343, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (2344, 2344, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2345, 2345, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2346, 2346, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2347, 2347, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2348, 2348, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2349, 2349, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2350, 2350, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2351, 2351, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (2352, 2352, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2353, 2353, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2354, 2354, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2355, 2355, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2356, 2356, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2357, 2357, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2358, 2358, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2359, 2359, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (2360, 2360, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2361, 2361, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2362, 2362, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2363, 2363, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2364, 2364, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2365, 2365, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2366, 2366, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2367, 2367, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part73
