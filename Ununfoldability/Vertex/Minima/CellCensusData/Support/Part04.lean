module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part04

open CellComplex

def rows0 : List Attachment := [
  (128, 90, [0, 1, 2, 3, 4, 5, 6, 7]),
  (129, 89, [0, 1, 2, 3, 4, 5, 6, 7]),
  (130, 1593, [0, 1, 2, 3, 4, 5, 6, 7]),
  (131, 81, [0, 1, 2, 3, 4, 5, 6, 7]),
  (132, 80, [0, 1, 2, 3, 4, 5, 6, 7]),
  (133, 1594, [0, 1, 2, 3, 4, 5, 6, 7]),
  (134, 76, [0, 1, 2, 3, 4, 5, 6, 7]),
  (135, 75, [0, 1, 2, 3, 4, 5, 6, 7])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (136, 1595, [0, 1, 2, 3, 4, 5, 6, 7]),
  (137, 73, [0, 1, 2, 3, 4, 5, 6, 7]),
  (138, 1596, [0, 1, 2, 3, 4, 5, 6, 7]),
  (139, 1597, [0, 1, 2, 3, 4, 5, 6, 7]),
  (140, 61, [0, 1, 2, 3, 4, 5, 6, 7]),
  (141, 60, [0, 1, 2, 3, 4, 5, 6, 7]),
  (142, 59, [0, 1, 2, 3, 4, 5, 6, 7]),
  (143, 58, [0, 1, 2, 3, 4, 5, 6, 7])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (144, 1598, [0, 1, 2, 3, 4, 5, 6, 7]),
  (145, 57, [0, 1, 2, 3, 4, 5, 6, 7]),
  (146, 56, [0, 1, 2, 3, 4, 5, 6, 7]),
  (147, 55, [0, 1, 2, 3, 4, 5, 6, 7]),
  (148, 1599, [0, 1, 2, 3, 4, 5, 6, 7]),
  (149, 69, [0, 1, 2, 3, 4, 5, 6, 7]),
  (150, 68, [0, 1, 2, 3, 4, 5, 6, 7]),
  (151, 67, [0, 1, 2, 3, 4, 5, 6, 7])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (152, 66, [0, 1, 2, 3, 4, 5, 6, 7]),
  (153, 65, [0, 1, 2, 3, 4, 5, 6, 7]),
  (154, 64, [0, 1, 2, 3, 4, 5, 6, 7]),
  (155, 63, [0, 1, 2, 3, 4, 5, 6, 7]),
  (156, 1600, [0, 1, 2, 3, 4, 5, 6, 7]),
  (157, 1601, [0, 1, 2, 3, 4, 5, 6, 7]),
  (158, 1602, [0, 1, 2, 3, 4, 5, 6, 7]),
  (159, 1603, [0, 1, 2, 3, 4, 5, 6, 7])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part04
