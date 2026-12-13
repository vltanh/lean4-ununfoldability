module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part13

open CellComplex

def rows0 : List Attachment := [
  (416, 1739, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (417, 210, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (418, 209, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (419, 260, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (420, 259, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (421, 401, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (422, 400, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (423, 397, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (424, 395, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (425, 394, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (426, 258, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (427, 393, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (428, 257, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (429, 253, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (430, 380, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (431, 379, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (432, 378, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (433, 366, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (434, 434, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (435, 433, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (436, 429, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (437, 1740, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (438, 202, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (439, 200, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (440, 247, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (441, 360, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (442, 359, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (443, 245, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (444, 243, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (445, 242, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (446, 350, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (447, 349, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part13
