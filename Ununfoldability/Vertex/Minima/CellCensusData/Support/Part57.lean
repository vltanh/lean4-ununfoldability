module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part57

open CellComplex

def rows0 : List Attachment := [
  (1824, 1135, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1825, 1130, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1826, 1124, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1827, 2007, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1828, 2008, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1829, 1087, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1830, 1081, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1831, 1080, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (1832, 2009, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1833, 2010, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1834, 2011, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1835, 1406, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1836, 1360, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1837, 1352, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1838, 1344, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1839, 2012, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (1840, 1302, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1841, 1273, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1842, 1162, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1843, 1158, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1844, 1154, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1845, 2013, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1846, 2014, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1847, 1448, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (1848, 2015, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1849, 1438, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1850, 1435, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1851, 1432, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1852, 2016, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1853, 1378, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1854, 1376, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1855, 1375, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part57
