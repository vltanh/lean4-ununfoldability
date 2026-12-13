module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part55

open CellComplex

def rows0 : List Attachment := [
  (1760, 1358, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1761, 1325, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1762, 1308, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1763, 1303, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1764, 1299, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1765, 1297, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1766, 1991, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1767, 1270, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (1768, 1268, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1769, 1253, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1770, 1992, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1771, 1993, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1772, 1994, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1773, 1995, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1774, 1163, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1775, 1160, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (1776, 1137, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1777, 1133, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1778, 1104, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1779, 1089, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1780, 1085, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1781, 1084, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1782, 1073, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1783, 1072, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (1784, 1069, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1785, 1059, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1786, 1408, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1787, 1391, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1788, 1367, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1789, 1355, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1790, 1351, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1791, 1996, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part55
