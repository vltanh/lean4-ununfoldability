module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part19

open CellComplex

def rows0 : List Attachment := [
  (608, 371, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (609, 370, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (610, 251, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (611, 250, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (612, 206, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (613, 369, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (614, 249, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (615, 368, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (616, 367, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (617, 1744, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (618, 205, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (619, 248, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (620, 204, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (621, 316, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (622, 315, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (623, 230, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (624, 435, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (625, 307, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (626, 306, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (627, 432, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (628, 426, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (629, 188, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (630, 300, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (631, 187, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (632, 365, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (633, 364, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (634, 363, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (635, 362, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (636, 454, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (637, 453, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (638, 452, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (639, 246, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part19
