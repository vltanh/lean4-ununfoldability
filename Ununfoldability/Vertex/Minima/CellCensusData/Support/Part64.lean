module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part64

open CellComplex

def rows0 : List Attachment := [
  (2048, 2076, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2049, 1484, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2050, 1481, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2051, 1480, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2052, 2077, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2053, 1475, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2054, 1469, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2055, 1462, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (2056, 1393, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2057, 1388, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2058, 1380, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2059, 1364, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2060, 1331, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2061, 1150, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2062, 1149, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2063, 1450, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (2064, 2078, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2065, 1444, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2066, 1442, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2067, 1192, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2068, 1185, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2069, 1184, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2070, 1179, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2071, 2079, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (2072, 1171, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2073, 1306, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2074, 1275, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2075, 1413, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2076, 1172, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2077, 1220, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2078, 1523, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2079, 1500, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part64
