module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part11

open CellComplex

def rows0 : List Attachment := [
  (352, 139, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (353, 110, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (354, 178, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (355, 160, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (356, 156, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (357, 155, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (358, 159, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (359, 130, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (360, 129, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (361, 128, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (362, 114, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (363, 127, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (364, 153, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (365, 174, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (366, 152, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (367, 151, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (368, 150, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (369, 117, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (370, 180, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (371, 173, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (372, 179, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (373, 146, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (374, 145, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (375, 169, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (376, 168, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (377, 144, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (378, 124, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (379, 167, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (380, 123, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (381, 157, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (382, 175, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (383, 1735, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part11
