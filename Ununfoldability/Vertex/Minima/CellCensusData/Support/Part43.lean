module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part43

open CellComplex

def rows0 : List Attachment := [
  (1376, 1260, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1377, 1259, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1378, 1843, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1379, 1252, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1380, 1249, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1381, 1247, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1382, 1844, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1383, 1242, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (1384, 1241, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1385, 1845, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1386, 1239, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1387, 1846, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1388, 1847, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1389, 1848, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1390, 1849, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1391, 1850, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (1392, 1851, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1393, 1852, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1394, 1853, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1395, 1165, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1396, 1159, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1397, 1155, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1398, 1153, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1399, 1140, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (1400, 1131, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1401, 1127, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1402, 1122, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1403, 1113, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1404, 1110, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1405, 1108, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1406, 1106, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1407, 1854, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part43
