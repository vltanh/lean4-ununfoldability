module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part20

open CellComplex

def rows0 : List Attachment := [
  (640, 354, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (641, 353, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (642, 351, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (643, 451, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (644, 347, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (645, 235, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (646, 340, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (647, 333, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (648, 321, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (649, 275, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (650, 355, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (651, 352, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (652, 308, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (653, 236, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (654, 341, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (655, 346, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (656, 345, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (657, 194, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (658, 450, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (659, 193, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (660, 192, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (661, 329, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (662, 309, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (663, 415, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (664, 361, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (665, 445, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (666, 431, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (667, 328, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (668, 304, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (669, 444, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (670, 197, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (671, 244, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part20
