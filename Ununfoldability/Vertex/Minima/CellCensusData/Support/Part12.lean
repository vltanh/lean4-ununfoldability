module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part12

open CellComplex

def rows0 : List Attachment := [
  (384, 198, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (385, 196, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (386, 195, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (387, 237, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (388, 336, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (389, 335, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (390, 325, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (391, 324, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (392, 232, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (393, 317, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (394, 231, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (395, 313, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (396, 311, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (397, 427, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (398, 425, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (399, 424, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (400, 298, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (401, 423, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (402, 297, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (403, 422, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (404, 185, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (405, 1736, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (406, 1737, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (407, 273, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (408, 221, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (409, 270, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (410, 412, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (411, 181, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (412, 1738, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (413, 213, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (414, 212, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (415, 211, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part12
