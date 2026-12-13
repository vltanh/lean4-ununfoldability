module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part48

open CellComplex

def rows0 : List Attachment := [
  (1536, 1512, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1537, 1511, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1538, 1510, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1539, 1509, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1540, 1905, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1541, 1906, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1542, 1501, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1543, 1494, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (1544, 1493, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1545, 1492, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1546, 1491, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1547, 1488, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1548, 1485, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1549, 1482, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1550, 1478, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1551, 1477, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (1552, 1907, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1553, 1908, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1554, 1909, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1555, 1910, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1556, 1911, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1557, 1470, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1558, 1465, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1559, 1464, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (1560, 1463, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1561, 1912, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1562, 1913, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1563, 1459, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1564, 1457, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1565, 1455, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1566, 1914, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1567, 1453, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part48
