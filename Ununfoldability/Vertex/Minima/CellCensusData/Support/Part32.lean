module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part32

open CellComplex

def rows0 : List Attachment := [
  (1024, 1792, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1025, 903, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1026, 902, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1027, 600, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1028, 895, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1029, 893, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1030, 886, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1031, 883, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (1032, 882, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1033, 881, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1034, 598, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1035, 880, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1036, 879, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1037, 595, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1038, 594, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1039, 1793, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (1040, 589, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1041, 874, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1042, 587, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1043, 1794, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1044, 584, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1045, 1795, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1046, 581, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1047, 577, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (1048, 862, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1049, 575, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1050, 861, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1051, 573, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1052, 1796, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1053, 569, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1054, 568, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1055, 566, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part32
