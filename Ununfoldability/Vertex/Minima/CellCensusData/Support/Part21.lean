module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part21

open CellComplex

def rows0 : List Attachment := [
  (672, 421, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (673, 438, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (674, 420, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (675, 310, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (676, 449, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (677, 301, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (678, 448, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (679, 1745, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (680, 655, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (681, 642, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (682, 623, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (683, 619, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (684, 618, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (685, 608, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (686, 884, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (687, 866, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (688, 865, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (689, 864, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (690, 855, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (691, 853, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (692, 852, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (693, 850, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (694, 849, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (695, 556, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (696, 848, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (697, 554, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (698, 1746, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (699, 543, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (700, 826, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (701, 1747, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (702, 1748, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (703, 1749, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part21
