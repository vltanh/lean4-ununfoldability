module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part46

open CellComplex

def rows0 : List Attachment := [
  (1472, 1121, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1473, 1118, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1474, 1117, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1475, 1116, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1476, 1881, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1477, 1097, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1478, 1882, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1479, 1883, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (1480, 1047, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1481, 1045, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1482, 1044, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1483, 1043, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1484, 1041, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1485, 1039, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1486, 1884, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1487, 1036, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (1488, 1885, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1489, 1886, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1490, 1035, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1491, 1034, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1492, 1031, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1493, 1029, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1494, 1028, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1495, 1887, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (1496, 1888, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1497, 1027, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1498, 1889, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1499, 1890, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1500, 1336, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1501, 1319, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1502, 1296, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1503, 1290, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part46
