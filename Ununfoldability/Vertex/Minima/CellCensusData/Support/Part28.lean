module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part28

open CellComplex

def rows0 : List Attachment := [
  (896, 471, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (897, 771, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (898, 469, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (899, 1778, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (900, 770, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (901, 467, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (902, 907, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (903, 906, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (904, 905, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (905, 891, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (906, 872, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (907, 869, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (908, 586, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (909, 553, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (910, 551, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (911, 548, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (912, 839, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (913, 837, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (914, 835, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (915, 834, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (916, 545, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (917, 537, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (918, 536, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (919, 487, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (920, 781, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (921, 483, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (922, 1779, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (923, 478, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (924, 477, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (925, 476, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (926, 473, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (927, 472, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part28
