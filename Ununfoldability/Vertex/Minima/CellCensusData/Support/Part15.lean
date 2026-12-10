module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part15

open CellComplex

def rows : List Attachment := [
  (480, 183, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (481, 282, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (482, 281, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (483, 280, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (484, 278, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (485, 277, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (486, 223, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (487, 222, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (488, 276, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (489, 414, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (490, 413, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (491, 274, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (492, 271, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (493, 182, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (494, 203, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (495, 201, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (496, 199, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (497, 358, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (498, 357, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (499, 356, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (500, 241, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (501, 348, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (502, 239, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (503, 447, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (504, 446, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (505, 441, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (506, 440, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (507, 326, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (508, 323, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (509, 437, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (510, 322, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (511, 189, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows_checked : ∀ row ∈ rows,
    AttachmentValid Maps.maps SupportCatalogue.maps row := by
  decide +kernel

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part15
