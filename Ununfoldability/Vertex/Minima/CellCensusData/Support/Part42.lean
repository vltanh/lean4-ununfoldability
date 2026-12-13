module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part42

open CellComplex

def rows0 : List Attachment := [
  (1344, 1830, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1345, 1030, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1346, 1831, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1347, 1832, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1348, 1833, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1349, 1834, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1350, 1835, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1351, 1836, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (1352, 1318, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1353, 1309, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1354, 1295, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1355, 1287, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1356, 1276, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1357, 1267, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1358, 1258, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1359, 1837, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (1360, 1403, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1361, 1383, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1362, 1838, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1363, 1357, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1364, 1347, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1365, 1341, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1366, 1338, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1367, 1839, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (1368, 1317, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1369, 1840, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1370, 1294, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1371, 1289, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1372, 1286, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1373, 1841, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1374, 1842, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1375, 1266, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part42
