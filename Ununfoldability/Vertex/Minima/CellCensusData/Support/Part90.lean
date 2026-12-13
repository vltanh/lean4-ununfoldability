module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part90

open CellComplex

def rows0 : List Attachment := [
  (2880, 2880, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2881, 2881, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2882, 2882, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2883, 2883, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2884, 2884, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2885, 2885, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2886, 2886, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2887, 2887, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (2888, 2888, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2889, 2889, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2890, 2890, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2891, 2891, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2892, 2892, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2893, 2893, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2894, 2894, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2895, 2895, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (2896, 2896, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2897, 2897, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2898, 2898, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2899, 2899, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2900, 2900, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2901, 2901, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2902, 2902, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2903, 2903, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (2904, 2904, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2905, 2905, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2906, 2906, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part90
