module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part89

open CellComplex

def rows0 : List Attachment := [
  (2848, 2848, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2849, 2849, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2850, 2850, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2851, 2851, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2852, 2852, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2853, 2853, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2854, 2854, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2855, 2855, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (2856, 2856, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2857, 2857, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2858, 2858, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2859, 2859, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2860, 2860, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2861, 2861, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2862, 2862, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2863, 2863, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (2864, 2864, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2865, 2865, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2866, 2866, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2867, 2867, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2868, 2868, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2869, 2869, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2870, 2870, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2871, 2871, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (2872, 2872, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2873, 2873, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2874, 2874, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2875, 2875, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2876, 2876, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2877, 2877, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2878, 2878, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2879, 2879, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part89
