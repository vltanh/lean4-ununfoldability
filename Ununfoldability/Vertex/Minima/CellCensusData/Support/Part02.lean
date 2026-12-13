module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part02

open CellComplex

def rows0 : List Attachment := [
  (64, 18, [0, 1, 2, 3, 4, 5, 6, 7]),
  (65, 1575, [0, 1, 2, 3, 4, 5, 6, 7]),
  (66, 1576, [0, 1, 2, 3, 4, 5, 6, 7]),
  (67, 35, [0, 1, 2, 3, 4, 5, 6, 7]),
  (68, 16, [0, 1, 2, 3, 4, 5, 6, 7]),
  (69, 1577, [0, 1, 2, 3, 4, 5, 6, 7]),
  (70, 34, [0, 1, 2, 3, 4, 5, 6, 7]),
  (71, 33, [0, 1, 2, 3, 4, 5, 6, 7])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (72, 32, [0, 1, 2, 3, 4, 5, 6, 7]),
  (73, 1578, [0, 1, 2, 3, 4, 5, 6, 7]),
  (74, 31, [0, 1, 2, 3, 4, 5, 6, 7]),
  (75, 30, [0, 1, 2, 3, 4, 5, 6, 7]),
  (76, 47, [0, 1, 2, 3, 4, 5, 6, 7]),
  (77, 46, [0, 1, 2, 3, 4, 5, 6, 7]),
  (78, 45, [0, 1, 2, 3, 4, 5, 6, 7]),
  (79, 43, [0, 1, 2, 3, 4, 5, 6, 7])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (80, 40, [0, 1, 2, 3, 4, 5, 6, 7]),
  (81, 1579, [0, 1, 2, 3, 4, 5, 6, 7]),
  (82, 29, [0, 1, 2, 3, 4, 5, 6, 7]),
  (83, 28, [0, 1, 2, 3, 4, 5, 6, 7]),
  (84, 27, [0, 1, 2, 3, 4, 5, 6, 7]),
  (85, 51, [0, 1, 2, 3, 4, 5, 6, 7]),
  (86, 50, [0, 1, 2, 3, 4, 5, 6, 7]),
  (87, 25, [0, 1, 2, 3, 4, 5, 6, 7])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (88, 24, [0, 1, 2, 3, 4, 5, 6, 7]),
  (89, 23, [0, 1, 2, 3, 4, 5, 6, 7]),
  (90, 49, [0, 1, 2, 3, 4, 5, 6, 7]),
  (91, 22, [0, 1, 2, 3, 4, 5, 6, 7]),
  (92, 44, [0, 1, 2, 3, 4, 5, 6, 7]),
  (93, 19, [0, 1, 2, 3, 4, 5, 6, 7]),
  (94, 17, [0, 1, 2, 3, 4, 5, 6, 7]),
  (95, 36, [0, 1, 2, 3, 4, 5, 6, 7])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part02
