module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part47

open CellComplex

def rows0 : List Attachment := [
  (1504, 1288, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1505, 1891, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1506, 1228, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1507, 1226, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1508, 1219, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1509, 1217, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1510, 1892, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1511, 1195, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (1512, 1194, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1513, 1193, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1514, 1096, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1515, 1083, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1516, 1071, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1517, 1068, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1518, 1893, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1519, 1894, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (1520, 1895, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1521, 1896, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1522, 1042, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1523, 1040, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1524, 1038, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1525, 1037, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1526, 1897, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1527, 1898, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (1528, 1899, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1529, 1900, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1530, 1901, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1531, 1902, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1532, 1903, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1533, 1904, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1534, 1515, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1535, 1513, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part47
