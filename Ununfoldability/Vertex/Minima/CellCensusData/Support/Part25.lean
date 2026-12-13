module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part25

open CellComplex

def rows0 : List Attachment := [
  (800, 535, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (801, 533, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (802, 531, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (803, 526, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (804, 524, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (805, 523, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (806, 520, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (807, 519, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (808, 1769, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (809, 517, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (810, 812, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (811, 810, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (812, 809, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (813, 513, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (814, 805, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (815, 804, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (816, 797, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (817, 795, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (818, 792, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (819, 505, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (820, 790, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (821, 502, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (822, 495, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (823, 787, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (824, 494, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (825, 1770, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (826, 493, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (827, 492, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (828, 490, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (829, 489, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (830, 784, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (831, 780, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part25
