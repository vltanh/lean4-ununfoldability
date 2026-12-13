module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part10

open CellComplex

def rows0 : List Attachment := [
  (320, 125, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (321, 113, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (322, 112, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (323, 149, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (324, 116, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (325, 172, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (326, 171, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (327, 148, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (328, 170, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (329, 147, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (330, 143, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (331, 177, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (332, 111, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (333, 121, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (334, 142, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (335, 141, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (336, 166, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (337, 138, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (338, 137, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (339, 115, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (340, 136, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (341, 135, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (342, 134, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (343, 164, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (344, 163, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (345, 162, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (346, 132, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (347, 119, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (348, 154, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (349, 122, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (350, 140, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (351, 165, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part10
