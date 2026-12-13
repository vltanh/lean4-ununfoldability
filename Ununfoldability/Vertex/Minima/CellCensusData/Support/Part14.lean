module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part14

open CellComplex

def rows0 : List Attachment := [
  (448, 240, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (449, 238, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (450, 344, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (451, 343, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (452, 342, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (453, 339, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (454, 338, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (455, 337, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (456, 443, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (457, 442, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (458, 334, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (459, 332, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (460, 331, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (461, 330, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (462, 439, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (463, 327, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (464, 234, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (465, 320, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (466, 233, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (467, 191, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (468, 319, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (469, 318, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (470, 190, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (471, 229, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (472, 314, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (473, 305, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (474, 428, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (475, 228, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (476, 302, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (477, 227, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (478, 299, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (479, 186, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part14
