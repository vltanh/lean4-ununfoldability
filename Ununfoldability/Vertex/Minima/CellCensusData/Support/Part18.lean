module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part18

open CellComplex

def rows0 : List Attachment := [
  (576, 399, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (577, 398, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (578, 459, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (579, 396, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (580, 392, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (581, 256, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (582, 255, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (583, 391, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (584, 390, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (585, 389, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (586, 388, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (587, 387, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (588, 254, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (589, 386, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (590, 385, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (591, 384, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (592, 458, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (593, 383, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (594, 457, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (595, 208, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (596, 382, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (597, 381, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (598, 377, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (599, 456, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (600, 376, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (601, 375, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (602, 207, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (603, 374, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (604, 455, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (605, 373, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (606, 252, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (607, 372, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part18
