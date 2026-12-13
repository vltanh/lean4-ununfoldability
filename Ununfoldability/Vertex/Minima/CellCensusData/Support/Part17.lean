module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part17

open CellComplex

def rows0 : List Attachment := [
  (544, 218, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (545, 217, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (546, 1742, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (547, 216, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (548, 215, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (549, 214, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (550, 411, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (551, 410, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (552, 409, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (553, 268, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (554, 267, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (555, 408, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (556, 407, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (557, 406, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (558, 405, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (559, 266, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (560, 265, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (561, 404, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (562, 264, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (563, 403, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (564, 263, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (565, 262, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (566, 1743, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (567, 261, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (568, 466, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (569, 465, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (570, 402, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (571, 464, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (572, 463, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (573, 462, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (574, 461, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (575, 460, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part17
