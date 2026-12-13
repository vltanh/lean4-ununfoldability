module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part06

open CellComplex

def rows0 : List Attachment := [
  (192, 1626, [0, 1, 2, 3, 4, 5, 6, 7]),
  (193, 1627, [0, 1, 2, 3, 4, 5, 6, 7]),
  (194, 1628, [0, 1, 2, 3, 4, 5, 6, 7]),
  (195, 1629, [0, 1, 2, 3, 4, 5, 6, 7]),
  (196, 1630, [0, 1, 2, 3, 4, 5, 6, 7]),
  (197, 1631, [0, 1, 2, 3, 4, 5, 6, 7]),
  (198, 1632, [0, 1, 2, 3, 4, 5, 6, 7]),
  (199, 1633, [0, 1, 2, 3, 4, 5, 6, 7])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (200, 1634, [0, 1, 2, 3, 4, 5, 6, 7]),
  (201, 1635, [0, 1, 2, 3, 4, 5, 6, 7]),
  (202, 1636, [0, 1, 2, 3, 4, 5, 6, 7]),
  (203, 1637, [0, 1, 2, 3, 4, 5, 6, 7]),
  (204, 1638, [0, 1, 2, 3, 4, 5, 6, 7]),
  (205, 1639, [0, 1, 2, 3, 4, 5, 6, 7]),
  (206, 1640, [0, 1, 2, 3, 4, 5, 6, 7]),
  (207, 1641, [0, 1, 2, 3, 4, 5, 6, 7])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (208, 1642, [0, 1, 2, 3, 4, 5, 6, 7]),
  (209, 1643, [0, 1, 2, 3, 4, 5, 6, 7]),
  (210, 1644, [0, 1, 2, 3, 4, 5, 6, 7]),
  (211, 1645, [0, 1, 2, 3, 4, 5, 6, 7]),
  (212, 1646, [0, 1, 2, 3, 4, 5, 6, 7]),
  (213, 1647, [0, 1, 2, 3, 4, 5, 6, 7]),
  (214, 1648, [0, 1, 2, 3, 4, 5, 6, 7]),
  (215, 1649, [0, 1, 2, 3, 4, 5, 6, 7])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (216, 1650, [0, 1, 2, 3, 4, 5, 6, 7]),
  (217, 1651, [0, 1, 2, 3, 4, 5, 6, 7]),
  (218, 1652, [0, 1, 2, 3, 4, 5, 6, 7]),
  (219, 1653, [0, 1, 2, 3, 4, 5, 6, 7]),
  (220, 1654, [0, 1, 2, 3, 4, 5, 6, 7]),
  (221, 1655, [0, 1, 2, 3, 4, 5, 6, 7]),
  (222, 1656, [0, 1, 2, 3, 4, 5, 6, 7]),
  (223, 1657, [0, 1, 2, 3, 4, 5, 6, 7])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part06
