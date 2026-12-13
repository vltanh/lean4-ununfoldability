module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part60

open CellComplex

def rows0 : List Attachment := [
  (1920, 2029, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1921, 1519, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1922, 1518, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1923, 1517, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1924, 2030, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1925, 1505, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1926, 1503, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1927, 1502, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (1928, 2031, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1929, 1498, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1930, 1496, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1931, 1495, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1932, 2032, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1933, 1490, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1934, 1489, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1935, 2033, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (1936, 2034, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1937, 1487, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1938, 1486, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1939, 1483, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1940, 1479, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1941, 2035, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1942, 1474, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1943, 1472, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (1944, 2036, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1945, 1468, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1946, 2037, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1947, 2038, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1948, 2039, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1949, 2040, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1950, 2041, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1951, 1461, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part60
