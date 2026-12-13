module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part51

open CellComplex

def rows0 : List Attachment := [
  (1632, 1942, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1633, 1943, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1634, 1944, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1635, 1945, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1636, 1946, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1637, 1362, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1638, 1359, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1639, 1947, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (1640, 1350, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1641, 1348, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1642, 1948, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1643, 1342, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1644, 1339, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1645, 1191, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1646, 1190, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1647, 1189, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (1648, 1188, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1649, 1949, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1650, 1177, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1651, 1175, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1652, 1950, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1653, 1169, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1654, 1168, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1655, 1166, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (1656, 1951, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1657, 1161, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1658, 1156, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1659, 1147, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1660, 1145, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1661, 1143, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1662, 1141, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1663, 1952, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part51
