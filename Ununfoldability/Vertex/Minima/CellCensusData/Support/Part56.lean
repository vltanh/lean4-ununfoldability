module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part56

open CellComplex

def rows0 : List Attachment := [
  (1792, 1274, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1793, 1265, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1794, 1263, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1795, 1256, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1796, 1250, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1797, 1997, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1798, 1243, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1799, 1164, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (1800, 1157, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1801, 1139, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1802, 1105, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1803, 1998, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1804, 1999, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1805, 2000, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1806, 1060, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1807, 2001, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (1808, 1386, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1809, 1363, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1810, 1356, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1811, 1343, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1812, 1323, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1813, 1307, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1814, 1293, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1815, 1292, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (1816, 1254, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1817, 1251, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1818, 1248, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1819, 2002, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1820, 2003, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1821, 2004, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1822, 2005, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1823, 2006, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part56
