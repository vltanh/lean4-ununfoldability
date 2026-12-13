module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part23

open CellComplex

def rows0 : List Attachment := [
  (736, 706, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (737, 704, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (738, 703, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (739, 1761, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (740, 700, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (741, 901, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (742, 890, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (743, 878, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (744, 877, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (745, 876, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (746, 868, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (747, 860, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (748, 856, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (749, 1762, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (750, 696, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (751, 1763, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (752, 677, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (753, 670, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (754, 668, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (755, 665, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (756, 657, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (757, 954, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (758, 948, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (759, 945, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (760, 647, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (761, 933, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (762, 929, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (763, 924, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (764, 638, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (765, 635, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (766, 633, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (767, 631, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part23
