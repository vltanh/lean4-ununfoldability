module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part08

open CellComplex

def rows0 : List Attachment := [
  (256, 1690, [0, 1, 2, 3, 4, 5, 6, 7]),
  (257, 1691, [0, 1, 2, 3, 4, 5, 6, 7]),
  (258, 1692, [0, 1, 2, 3, 4, 5, 6, 7]),
  (259, 1693, [0, 1, 2, 3, 4, 5, 6, 7]),
  (260, 1694, [0, 1, 2, 3, 4, 5, 6, 7]),
  (261, 1695, [0, 1, 2, 3, 4, 5, 6, 7]),
  (262, 1696, [0, 1, 2, 3, 4, 5, 6, 7]),
  (263, 1697, [0, 1, 2, 3, 4, 5, 6, 7])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (264, 1698, [0, 1, 2, 3, 4, 5, 6, 7]),
  (265, 1699, [0, 1, 2, 3, 4, 5, 6, 7]),
  (266, 1700, [0, 1, 2, 3, 4, 5, 6, 7]),
  (267, 1701, [0, 1, 2, 3, 4, 5, 6, 7]),
  (268, 1702, [0, 1, 2, 3, 4, 5, 6, 7]),
  (269, 1703, [0, 1, 2, 3, 4, 5, 6, 7]),
  (270, 1704, [0, 1, 2, 3, 4, 5, 6, 7]),
  (271, 1705, [0, 1, 2, 3, 4, 5, 6, 7])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (272, 1706, [0, 1, 2, 3, 4, 5, 6, 7]),
  (273, 1707, [0, 1, 2, 3, 4, 5, 6, 7]),
  (274, 1708, [0, 1, 2, 3, 4, 5, 6, 7]),
  (275, 1709, [0, 1, 2, 3, 4, 5, 6, 7]),
  (276, 1710, [0, 1, 2, 3, 4, 5, 6, 7]),
  (277, 1711, [0, 1, 2, 3, 4, 5, 6, 7]),
  (278, 1712, [0, 1, 2, 3, 4, 5, 6, 7]),
  (279, 1713, [0, 1, 2, 3, 4, 5, 6, 7])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (280, 1714, [0, 1, 2, 3, 4, 5, 6, 7]),
  (281, 1715, [0, 1, 2, 3, 4, 5, 6, 7]),
  (282, 1716, [0, 1, 2, 3, 4, 5, 6, 7]),
  (283, 1717, [0, 1, 2, 3, 4, 5, 6, 7]),
  (284, 1718, [0, 1, 2, 3, 4, 5, 6, 7]),
  (285, 1719, [0, 1, 2, 3, 4, 5, 6, 7]),
  (286, 1720, [0, 1, 2, 3, 4, 5, 6, 7]),
  (287, 1721, [0, 1, 2, 3, 4, 5, 6, 7])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part08
