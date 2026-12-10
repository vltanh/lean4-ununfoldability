module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part34

open CellComplex

def rows0 : List Attachment := [
  (1088, 648, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1089, 935, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1090, 644, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1091, 930, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1092, 925, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1093, 1803, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1094, 640, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1095, 639, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, AttachmentValid Maps.maps SupportCatalogue.maps row := by
  decide +kernel

def rows1 : List Attachment := [
  (1096, 637, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1097, 636, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1098, 1804, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1099, 634, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1100, 632, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1101, 628, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1102, 626, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1103, 911, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, AttachmentValid Maps.maps SupportCatalogue.maps row := by
  decide +kernel

def rows2 : List Attachment := [
  (1104, 622, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1105, 534, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1106, 821, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1107, 532, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1108, 516, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1109, 813, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1110, 811, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1111, 514, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, AttachmentValid Maps.maps SupportCatalogue.maps row := by
  decide +kernel

def rows3 : List Attachment := [
  (1112, 509, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1113, 799, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1114, 793, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1115, 1805, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1116, 496, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1117, 788, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1118, 690, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1119, 686, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows3_checked : ∀ row ∈ rows3, AttachmentValid Maps.maps SupportCatalogue.maps row := by
  decide +kernel

def rows : List Attachment :=
  rows0 ++
  rows1 ++
  rows2 ++
  rows3

theorem rows_checked : ∀ row ∈ rows, AttachmentValid Maps.maps SupportCatalogue.maps row := by
  unfold rows
  refine List.forall_mem_append.mpr ⟨?_, rows3_checked⟩
  refine List.forall_mem_append.mpr ⟨?_, rows2_checked⟩
  refine List.forall_mem_append.mpr ⟨?_, rows1_checked⟩
  exact rows0_checked

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part34
