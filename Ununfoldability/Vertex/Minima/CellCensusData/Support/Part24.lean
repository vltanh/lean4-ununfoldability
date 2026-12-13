module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part24

open CellComplex

def rows0 : List Attachment := [
  (768, 629, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (769, 914, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (770, 913, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (771, 625, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (772, 910, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (773, 621, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (774, 1764, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (775, 610, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (776, 609, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (777, 599, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (778, 889, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (779, 885, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (780, 593, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (781, 592, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (782, 871, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (783, 867, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (784, 585, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (785, 1765, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (786, 582, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (787, 580, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (788, 572, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (789, 567, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (790, 857, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (791, 854, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (792, 562, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (793, 851, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (794, 560, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (795, 1766, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (796, 557, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (797, 555, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (798, 1767, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (799, 1768, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part24
