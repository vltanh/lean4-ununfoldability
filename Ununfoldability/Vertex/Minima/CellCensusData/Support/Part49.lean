module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part49

open CellComplex

def rows0 : List Attachment := [
  (1568, 1452, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1569, 1915, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1570, 1451, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1571, 1916, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1572, 1917, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1573, 1918, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1574, 1919, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1575, 1920, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (1576, 1921, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1577, 1332, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1578, 1326, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1579, 1321, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1580, 1320, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1581, 1316, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1582, 1315, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1583, 1312, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (1584, 1311, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1585, 1310, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1586, 1922, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1587, 1304, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1588, 1300, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1589, 1298, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1590, 1923, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1591, 1291, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (1592, 1924, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1593, 1925, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1594, 1926, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1595, 1279, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1596, 1278, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1597, 1277, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1598, 1927, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1599, 1928, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part49
