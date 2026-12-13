module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part88

open CellComplex

def rows0 : List Attachment := [
  (2816, 2816, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2817, 2817, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2818, 2818, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2819, 2819, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2820, 2820, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2821, 2821, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2822, 2822, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2823, 2823, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (2824, 2824, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2825, 2825, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2826, 2826, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2827, 2827, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2828, 2828, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2829, 2829, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2830, 2830, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2831, 2831, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (2832, 2832, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2833, 2833, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2834, 2834, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2835, 2835, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2836, 2836, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2837, 2837, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2838, 2838, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2839, 2839, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (2840, 2840, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2841, 2841, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2842, 2842, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2843, 2843, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2844, 2844, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2845, 2845, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2846, 2846, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2847, 2847, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part88
