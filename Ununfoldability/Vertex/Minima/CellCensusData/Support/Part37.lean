module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part37

open CellComplex

def rows0 : List Attachment := [
  (1184, 934, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1185, 915, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1186, 900, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1187, 894, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1188, 892, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1189, 875, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1190, 588, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1191, 873, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (1192, 870, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1193, 858, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1194, 522, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1195, 807, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1196, 783, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1197, 782, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1198, 960, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1199, 953, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (1200, 950, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1201, 630, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1202, 583, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1203, 571, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1204, 859, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1205, 563, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1206, 808, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1207, 1812, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (1208, 680, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1209, 674, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1210, 936, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1211, 932, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1212, 926, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1213, 627, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1214, 897, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1215, 888, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part37
