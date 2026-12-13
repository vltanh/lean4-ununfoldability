module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part40

open CellComplex

def rows0 : List Attachment := [
  (1280, 981, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1281, 692, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1282, 607, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1283, 606, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1284, 904, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1285, 605, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1286, 899, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1287, 970, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (1288, 969, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1289, 967, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1290, 965, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1291, 664, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1292, 963, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1293, 579, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1294, 863, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1295, 578, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (1296, 1817, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1297, 1011, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1298, 994, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1299, 699, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1300, 691, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1301, 968, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1302, 966, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1303, 962, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (1304, 961, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1305, 941, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1306, 940, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1307, 922, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1308, 762, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1309, 761, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1310, 693, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1311, 822, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part40
