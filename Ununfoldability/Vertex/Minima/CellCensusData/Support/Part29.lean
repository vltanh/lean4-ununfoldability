module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part29

open CellComplex

def rows0 : List Attachment := [
  (928, 470, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (929, 468, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (930, 1780, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (931, 1781, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (932, 1782, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (933, 1783, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (934, 769, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (935, 767, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (936, 766, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (937, 764, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (938, 763, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (939, 759, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (940, 758, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (941, 757, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (942, 756, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (943, 1784, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (944, 1785, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (945, 753, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (946, 752, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (947, 1022, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (948, 1021, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (949, 1020, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (950, 1019, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (951, 1018, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (952, 1017, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (953, 1016, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (954, 750, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (955, 1015, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (956, 1014, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (957, 1013, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (958, 748, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (959, 1012, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part29
