module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part54

open CellComplex

def rows0 : List Attachment := [
  (1728, 1979, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1729, 1328, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1730, 1980, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1731, 1981, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1732, 1982, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1733, 1983, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1734, 1984, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1735, 1255, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (1736, 1174, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1737, 1148, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1738, 1146, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1739, 1144, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1740, 1142, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1741, 1985, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1742, 1136, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1743, 1132, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (1744, 1986, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1745, 1128, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1746, 1123, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1747, 1095, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1748, 1093, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1749, 1091, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1750, 1088, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1751, 1987, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (1752, 1053, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1753, 1988, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1754, 1989, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1755, 1990, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1756, 1414, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1757, 1394, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1758, 1365, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1759, 1361, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part54
