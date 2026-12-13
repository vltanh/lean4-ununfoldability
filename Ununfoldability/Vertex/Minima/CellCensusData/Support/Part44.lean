module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part44

open CellComplex

def rows0 : List Attachment := [
  (1408, 1103, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1409, 1102, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1410, 1855, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1411, 1099, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1412, 1856, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1413, 1857, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1414, 1858, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1415, 1859, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (1416, 1090, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1417, 1082, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1418, 1079, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1419, 1075, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1420, 1074, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1421, 1070, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1422, 1067, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1423, 1860, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (1424, 1861, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1425, 1862, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1426, 1863, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1427, 1061, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1428, 1864, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1429, 1058, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1430, 1056, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1431, 1865, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (1432, 1052, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1433, 1866, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1434, 1867, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1435, 1868, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1436, 1869, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1437, 1870, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1438, 1871, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1439, 1402, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part44
