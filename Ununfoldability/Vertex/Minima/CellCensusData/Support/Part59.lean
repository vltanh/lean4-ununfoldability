module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part59

open CellComplex

def rows0 : List Attachment := [
  (1888, 1126, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1889, 1119, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1890, 1101, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1891, 1098, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1892, 1033, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1893, 1032, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1894, 2024, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1895, 1377, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (1896, 1354, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1897, 1233, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1898, 1230, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1899, 1225, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1900, 1206, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1901, 2025, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1902, 2026, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1903, 1120, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (1904, 1048, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1905, 1046, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1906, 1532, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1907, 1531, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1908, 1530, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1909, 1529, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1910, 1528, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1911, 1527, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (1912, 1526, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1913, 1525, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1914, 1524, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1915, 2027, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1916, 2028, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1917, 1522, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1918, 1521, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1919, 1520, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part59
