module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part38

open CellComplex

def rows0 : List Attachment := [
  (1216, 887, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1217, 591, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1218, 564, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1219, 561, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1220, 507, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1221, 504, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1222, 485, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1223, 958, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (1224, 952, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1225, 946, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1226, 613, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1227, 515, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1228, 806, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1229, 1813, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1230, 984, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1231, 983, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (1232, 982, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1233, 687, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1234, 685, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1235, 683, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1236, 671, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1237, 641, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1238, 920, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1239, 1814, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (1240, 547, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1241, 841, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1242, 847, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1243, 832, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1244, 943, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1245, 939, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1246, 931, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1247, 928, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part38
