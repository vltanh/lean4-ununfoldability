module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part22

open CellComplex

def rows0 : List Attachment := [
  (704, 1750, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (705, 1751, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (706, 512, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (707, 511, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (708, 500, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (709, 499, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (710, 1752, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (711, 491, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (712, 1753, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (713, 488, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (714, 486, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (715, 779, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (716, 778, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (717, 777, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (718, 480, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (719, 776, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (720, 479, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (721, 775, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (722, 1754, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (723, 1755, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (724, 1756, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (725, 1757, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (726, 1758, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (727, 1759, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (728, 751, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (729, 749, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (730, 747, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (731, 745, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (732, 744, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (733, 731, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (734, 730, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (735, 1760, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part22
