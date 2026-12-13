module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part52

open CellComplex

def rows0 : List Attachment := [
  (1664, 1134, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1665, 1953, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1666, 1954, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1667, 1115, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1668, 1114, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1669, 1112, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1670, 1111, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1671, 1955, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (1672, 1109, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1673, 1107, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1674, 1956, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1675, 1957, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1676, 1958, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1677, 1959, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1678, 1100, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1679, 1960, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (1680, 1961, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1681, 1441, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1682, 1437, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1683, 1434, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1684, 1962, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1685, 1327, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1686, 1322, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1687, 1963, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (1688, 1964, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1689, 1965, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1690, 1305, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1691, 1301, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1692, 1966, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1693, 1183, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1694, 1182, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1695, 1180, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part52
