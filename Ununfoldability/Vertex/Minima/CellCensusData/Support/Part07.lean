module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part07

open CellComplex

def rows0 : List Attachment := [
  (224, 1658, [0, 1, 2, 3, 4, 5, 6, 7]),
  (225, 1659, [0, 1, 2, 3, 4, 5, 6, 7]),
  (226, 1660, [0, 1, 2, 3, 4, 5, 6, 7]),
  (227, 1661, [0, 1, 2, 3, 4, 5, 6, 7]),
  (228, 1662, [0, 1, 2, 3, 4, 5, 6, 7]),
  (229, 1663, [0, 1, 2, 3, 4, 5, 6, 7]),
  (230, 1664, [0, 1, 2, 3, 4, 5, 6, 7]),
  (231, 1665, [0, 1, 2, 3, 4, 5, 6, 7])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (232, 1666, [0, 1, 2, 3, 4, 5, 6, 7]),
  (233, 1667, [0, 1, 2, 3, 4, 5, 6, 7]),
  (234, 1668, [0, 1, 2, 3, 4, 5, 6, 7]),
  (235, 1669, [0, 1, 2, 3, 4, 5, 6, 7]),
  (236, 1670, [0, 1, 2, 3, 4, 5, 6, 7]),
  (237, 1671, [0, 1, 2, 3, 4, 5, 6, 7]),
  (238, 1672, [0, 1, 2, 3, 4, 5, 6, 7]),
  (239, 1673, [0, 1, 2, 3, 4, 5, 6, 7])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (240, 1674, [0, 1, 2, 3, 4, 5, 6, 7]),
  (241, 1675, [0, 1, 2, 3, 4, 5, 6, 7]),
  (242, 1676, [0, 1, 2, 3, 4, 5, 6, 7]),
  (243, 1677, [0, 1, 2, 3, 4, 5, 6, 7]),
  (244, 1678, [0, 1, 2, 3, 4, 5, 6, 7]),
  (245, 1679, [0, 1, 2, 3, 4, 5, 6, 7]),
  (246, 1680, [0, 1, 2, 3, 4, 5, 6, 7]),
  (247, 1681, [0, 1, 2, 3, 4, 5, 6, 7])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (248, 1682, [0, 1, 2, 3, 4, 5, 6, 7]),
  (249, 1683, [0, 1, 2, 3, 4, 5, 6, 7]),
  (250, 1684, [0, 1, 2, 3, 4, 5, 6, 7]),
  (251, 1685, [0, 1, 2, 3, 4, 5, 6, 7]),
  (252, 1686, [0, 1, 2, 3, 4, 5, 6, 7]),
  (253, 1687, [0, 1, 2, 3, 4, 5, 6, 7]),
  (254, 1688, [0, 1, 2, 3, 4, 5, 6, 7]),
  (255, 1689, [0, 1, 2, 3, 4, 5, 6, 7])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part07
