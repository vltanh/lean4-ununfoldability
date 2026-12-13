module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part63

open CellComplex

def rows0 : List Attachment := [
  (2016, 2067, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2017, 1428, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2018, 1421, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2019, 1419, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2020, 1418, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2021, 1417, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2022, 1401, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2023, 1399, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (2024, 1398, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2025, 1397, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2026, 1381, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2027, 1373, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2028, 1371, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2029, 1370, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2030, 1369, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2031, 1368, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (2032, 1333, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2033, 2068, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2034, 2069, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2035, 2070, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2036, 1476, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2037, 1467, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2038, 2071, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2039, 1422, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (2040, 1411, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2041, 1400, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2042, 1372, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2043, 1281, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2044, 2072, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2045, 2073, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2046, 2074, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2047, 2075, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part63
