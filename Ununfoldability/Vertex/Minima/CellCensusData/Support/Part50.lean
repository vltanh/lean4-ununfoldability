module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part50

open CellComplex

def rows0 : List Attachment := [
  (1600, 1271, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1601, 1269, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1602, 1262, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1603, 1261, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1604, 1929, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1605, 1930, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1606, 1245, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1607, 1931, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (1608, 1244, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1609, 1932, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1610, 1933, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1611, 1934, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1612, 1935, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1613, 1936, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1614, 1937, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1615, 1449, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (1616, 1938, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1617, 1440, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1618, 1439, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1619, 1436, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1620, 1433, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1621, 1431, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1622, 1939, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1623, 1415, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (1624, 1407, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1625, 1404, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1626, 1940, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1627, 1395, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1628, 1390, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1629, 1385, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1630, 1384, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1631, 1941, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part50
