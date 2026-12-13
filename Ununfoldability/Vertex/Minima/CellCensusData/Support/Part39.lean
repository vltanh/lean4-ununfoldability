module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part39

open CellComplex

def rows0 : List Attachment := [
  (1248, 919, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1249, 912, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1250, 909, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1251, 829, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1252, 828, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1253, 803, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1254, 695, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1255, 676, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (1256, 921, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1257, 846, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1258, 844, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1259, 530, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1260, 774, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1261, 1026, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1262, 768, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1263, 1025, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (1264, 1024, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1265, 765, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1266, 760, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1267, 1815, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1268, 755, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1269, 1023, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1270, 754, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1271, 735, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (1272, 732, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1273, 1006, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1274, 728, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1275, 726, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1276, 999, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1277, 1816, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1278, 709, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1279, 990, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part39
