module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part30

open CellComplex

def rows0 : List Attachment := [
  (960, 746, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (961, 743, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (962, 742, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (963, 741, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (964, 740, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (965, 739, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (966, 738, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (967, 737, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (968, 736, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (969, 1010, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (970, 1009, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (971, 1008, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (972, 734, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (973, 733, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (974, 1007, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (975, 1005, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (976, 1004, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (977, 1003, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (978, 729, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (979, 1002, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (980, 1001, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (981, 1000, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (982, 727, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (983, 725, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (984, 998, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (985, 997, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (986, 724, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (987, 996, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (988, 995, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (989, 723, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (990, 722, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (991, 721, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part30
