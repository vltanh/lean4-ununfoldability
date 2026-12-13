module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part45

open CellComplex

def rows0 : List Attachment := [
  (1440, 1382, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1441, 1374, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1442, 1345, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1443, 1340, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1444, 1337, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1445, 1872, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1446, 1232, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1447, 1227, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (1448, 1221, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1449, 1218, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1450, 1216, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1451, 1873, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1452, 1213, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1453, 1209, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1454, 1208, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1455, 1205, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (1456, 1203, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1457, 1202, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1458, 1201, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1459, 1200, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1460, 1199, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1461, 1874, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1462, 1198, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1463, 1875, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (1464, 1876, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1465, 1877, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1466, 1878, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1467, 1879, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1468, 1880, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1469, 1173, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1470, 1151, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1471, 1125, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part45
