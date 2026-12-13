module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part09

open CellComplex

def rows0 : List Attachment := [
  (288, 1722, [0, 1, 2, 3, 4, 5, 6, 7]),
  (289, 1723, [0, 1, 2, 3, 4, 5, 6, 7]),
  (290, 1724, [0, 1, 2, 3, 4, 5, 6, 7]),
  (291, 1725, [0, 1, 2, 3, 4, 5, 6, 7]),
  (292, 1726, [0, 1, 2, 3, 4, 5, 6, 7]),
  (293, 1727, [0, 1, 2, 3, 4, 5, 6, 7]),
  (294, 1728, [0, 1, 2, 3, 4, 5, 6, 7]),
  (295, 1729, [0, 1, 2, 3, 4, 5, 6, 7])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (296, 1730, [0, 1, 2, 3, 4, 5, 6, 7]),
  (297, 1731, [0, 1, 2, 3, 4, 5, 6, 7]),
  (298, 1732, [0, 1, 2, 3, 4, 5, 6, 7]),
  (299, 1733, [0, 1, 2, 3, 4, 5, 6, 7]),
  (300, 1734, [0, 1, 2, 3, 4, 5, 6, 7]),
  (301, 100, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (302, 102, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (303, 106, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (304, 99, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (305, 104, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (306, 101, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (307, 103, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (308, 105, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (309, 107, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (310, 120, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (311, 109, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (312, 133, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (313, 161, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (314, 131, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (315, 158, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (316, 176, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (317, 118, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (318, 108, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (319, 126, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part09
