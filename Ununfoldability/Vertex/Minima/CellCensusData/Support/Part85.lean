module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part85

open CellComplex

def rows0 : List Attachment := [
  (2720, 2720, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2721, 2721, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2722, 2722, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2723, 2723, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2724, 2724, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2725, 2725, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2726, 2726, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2727, 2727, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (2728, 2728, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2729, 2729, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2730, 2730, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2731, 2731, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2732, 2732, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2733, 2733, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2734, 2734, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2735, 2735, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (2736, 2736, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2737, 2737, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2738, 2738, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2739, 2739, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2740, 2740, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2741, 2741, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2742, 2742, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2743, 2743, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (2744, 2744, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2745, 2745, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2746, 2746, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2747, 2747, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2748, 2748, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2749, 2749, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2750, 2750, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2751, 2751, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part85
