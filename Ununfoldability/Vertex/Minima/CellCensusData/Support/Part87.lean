module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part87

open CellComplex

def rows0 : List Attachment := [
  (2784, 2784, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2785, 2785, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2786, 2786, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2787, 2787, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2788, 2788, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2789, 2789, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2790, 2790, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2791, 2791, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (2792, 2792, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2793, 2793, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2794, 2794, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2795, 2795, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2796, 2796, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2797, 2797, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2798, 2798, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2799, 2799, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (2800, 2800, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2801, 2801, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2802, 2802, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2803, 2803, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2804, 2804, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2805, 2805, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2806, 2806, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2807, 2807, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (2808, 2808, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2809, 2809, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2810, 2810, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2811, 2811, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2812, 2812, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2813, 2813, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2814, 2814, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2815, 2815, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part87
