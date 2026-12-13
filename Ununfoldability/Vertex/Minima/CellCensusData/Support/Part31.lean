module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part31

open CellComplex

def rows0 : List Attachment := [
  (992, 720, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (993, 1786, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (994, 719, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (995, 718, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (996, 717, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (997, 1787, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (998, 716, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (999, 993, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (1000, 992, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1001, 715, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1002, 714, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1003, 991, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1004, 713, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1005, 712, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1006, 711, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1007, 1788, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (1008, 1789, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1009, 710, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1010, 708, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1011, 707, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1012, 989, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1013, 705, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1014, 702, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1015, 701, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (1016, 1790, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1017, 617, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1018, 616, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1019, 615, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1020, 614, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1021, 1791, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1022, 612, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1023, 611, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part31
