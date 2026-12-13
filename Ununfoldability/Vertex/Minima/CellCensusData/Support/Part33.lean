module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part33

open CellComplex

def rows0 : List Attachment := [
  (1056, 1797, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1057, 559, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1058, 1798, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1059, 558, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1060, 1799, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1061, 1800, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1062, 1801, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1063, 1802, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (1064, 698, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1065, 988, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1066, 987, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1067, 986, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1068, 985, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1069, 689, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1070, 688, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1071, 682, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (1072, 979, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1073, 977, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1074, 976, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1075, 975, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1076, 672, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1077, 974, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1078, 973, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1079, 662, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (1080, 660, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1081, 658, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1082, 656, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1083, 956, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1084, 949, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1085, 653, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1086, 651, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1087, 649, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part33
