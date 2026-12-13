module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part03

open CellComplex

def rows0 : List Attachment := [
  (96, 38, [0, 1, 2, 3, 4, 5, 6, 7]),
  (97, 37, [0, 1, 2, 3, 4, 5, 6, 7]),
  (98, 48, [0, 1, 2, 3, 4, 5, 6, 7]),
  (99, 1580, [0, 1, 2, 3, 4, 5, 6, 7]),
  (100, 78, [0, 1, 2, 3, 4, 5, 6, 7]),
  (101, 74, [0, 1, 2, 3, 4, 5, 6, 7]),
  (102, 72, [0, 1, 2, 3, 4, 5, 6, 7]),
  (103, 71, [0, 1, 2, 3, 4, 5, 6, 7])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (104, 70, [0, 1, 2, 3, 4, 5, 6, 7]),
  (105, 1581, [0, 1, 2, 3, 4, 5, 6, 7]),
  (106, 62, [0, 1, 2, 3, 4, 5, 6, 7]),
  (107, 1582, [0, 1, 2, 3, 4, 5, 6, 7]),
  (108, 1583, [0, 1, 2, 3, 4, 5, 6, 7]),
  (109, 1584, [0, 1, 2, 3, 4, 5, 6, 7]),
  (110, 1585, [0, 1, 2, 3, 4, 5, 6, 7]),
  (111, 54, [0, 1, 2, 3, 4, 5, 6, 7])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (112, 53, [0, 1, 2, 3, 4, 5, 6, 7]),
  (113, 52, [0, 1, 2, 3, 4, 5, 6, 7]),
  (114, 1586, [0, 1, 2, 3, 4, 5, 6, 7]),
  (115, 1587, [0, 1, 2, 3, 4, 5, 6, 7]),
  (116, 1588, [0, 1, 2, 3, 4, 5, 6, 7]),
  (117, 1589, [0, 1, 2, 3, 4, 5, 6, 7]),
  (118, 1590, [0, 1, 2, 3, 4, 5, 6, 7]),
  (119, 86, [0, 1, 2, 3, 4, 5, 6, 7])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (120, 84, [0, 1, 2, 3, 4, 5, 6, 7]),
  (121, 82, [0, 1, 2, 3, 4, 5, 6, 7]),
  (122, 79, [0, 1, 2, 3, 4, 5, 6, 7]),
  (123, 77, [0, 1, 2, 3, 4, 5, 6, 7]),
  (124, 1591, [0, 1, 2, 3, 4, 5, 6, 7]),
  (125, 93, [0, 1, 2, 3, 4, 5, 6, 7]),
  (126, 1592, [0, 1, 2, 3, 4, 5, 6, 7]),
  (127, 92, [0, 1, 2, 3, 4, 5, 6, 7])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part03
