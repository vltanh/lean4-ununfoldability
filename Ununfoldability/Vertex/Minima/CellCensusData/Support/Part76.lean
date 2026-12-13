module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part76

open CellComplex

def rows0 : List Attachment := [
  (2432, 2432, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2433, 2433, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2434, 2434, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2435, 2435, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2436, 2436, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2437, 2437, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2438, 2438, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2439, 2439, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (2440, 2440, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2441, 2441, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2442, 2442, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2443, 2443, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2444, 2444, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2445, 2445, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2446, 2446, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2447, 2447, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (2448, 2448, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2449, 2449, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2450, 2450, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2451, 2451, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2452, 2452, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2453, 2453, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2454, 2454, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2455, 2455, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (2456, 2456, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2457, 2457, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2458, 2458, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2459, 2459, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2460, 2460, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2461, 2461, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2462, 2462, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2463, 2463, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part76
