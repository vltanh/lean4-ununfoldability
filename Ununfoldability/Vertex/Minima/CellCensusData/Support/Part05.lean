module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part05

open CellComplex

def rows0 : List Attachment := [
  (160, 98, [0, 1, 2, 3, 4, 5, 6, 7]),
  (161, 97, [0, 1, 2, 3, 4, 5, 6, 7]),
  (162, 96, [0, 1, 2, 3, 4, 5, 6, 7]),
  (163, 1604, [0, 1, 2, 3, 4, 5, 6, 7]),
  (164, 95, [0, 1, 2, 3, 4, 5, 6, 7]),
  (165, 94, [0, 1, 2, 3, 4, 5, 6, 7]),
  (166, 88, [0, 1, 2, 3, 4, 5, 6, 7]),
  (167, 87, [0, 1, 2, 3, 4, 5, 6, 7])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (168, 85, [0, 1, 2, 3, 4, 5, 6, 7]),
  (169, 83, [0, 1, 2, 3, 4, 5, 6, 7]),
  (170, 1605, [0, 1, 2, 3, 4, 5, 6, 7]),
  (171, 1606, [0, 1, 2, 3, 4, 5, 6, 7]),
  (172, 91, [0, 1, 2, 3, 4, 5, 6, 7]),
  (173, 1607, [0, 1, 2, 3, 4, 5, 6, 7]),
  (174, 1608, [0, 1, 2, 3, 4, 5, 6, 7]),
  (175, 1609, [0, 1, 2, 3, 4, 5, 6, 7])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (176, 1610, [0, 1, 2, 3, 4, 5, 6, 7]),
  (177, 1611, [0, 1, 2, 3, 4, 5, 6, 7]),
  (178, 1612, [0, 1, 2, 3, 4, 5, 6, 7]),
  (179, 1613, [0, 1, 2, 3, 4, 5, 6, 7]),
  (180, 1614, [0, 1, 2, 3, 4, 5, 6, 7]),
  (181, 1615, [0, 1, 2, 3, 4, 5, 6, 7]),
  (182, 1616, [0, 1, 2, 3, 4, 5, 6, 7]),
  (183, 1617, [0, 1, 2, 3, 4, 5, 6, 7])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (184, 1618, [0, 1, 2, 3, 4, 5, 6, 7]),
  (185, 1619, [0, 1, 2, 3, 4, 5, 6, 7]),
  (186, 1620, [0, 1, 2, 3, 4, 5, 6, 7]),
  (187, 1621, [0, 1, 2, 3, 4, 5, 6, 7]),
  (188, 1622, [0, 1, 2, 3, 4, 5, 6, 7]),
  (189, 1623, [0, 1, 2, 3, 4, 5, 6, 7]),
  (190, 1624, [0, 1, 2, 3, 4, 5, 6, 7]),
  (191, 1625, [0, 1, 2, 3, 4, 5, 6, 7])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part05
