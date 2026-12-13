module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part86

open CellComplex

def rows0 : List Attachment := [
  (2752, 2752, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2753, 2753, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2754, 2754, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2755, 2755, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2756, 2756, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2757, 2757, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2758, 2758, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2759, 2759, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (2760, 2760, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2761, 2761, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2762, 2762, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2763, 2763, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2764, 2764, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2765, 2765, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2766, 2766, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2767, 2767, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (2768, 2768, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2769, 2769, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2770, 2770, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2771, 2771, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2772, 2772, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2773, 2773, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2774, 2774, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2775, 2775, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (2776, 2776, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2777, 2777, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2778, 2778, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2779, 2779, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2780, 2780, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2781, 2781, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2782, 2782, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2783, 2783, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part86
