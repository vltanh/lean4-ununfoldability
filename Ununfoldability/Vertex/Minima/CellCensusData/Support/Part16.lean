module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part16

open CellComplex

def rows0 : List Attachment := [
  (512, 296, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (513, 292, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (514, 419, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (515, 418, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (516, 291, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (517, 288, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (518, 417, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (519, 286, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (520, 184, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (521, 284, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (522, 416, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (523, 283, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (524, 225, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (525, 279, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (526, 224, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (527, 1741, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (528, 272, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (529, 269, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (530, 436, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (531, 312, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (532, 430, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (533, 303, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (534, 226, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (535, 295, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (536, 294, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (537, 293, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (538, 290, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (539, 289, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (540, 287, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (541, 285, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (542, 220, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (543, 219, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part16
