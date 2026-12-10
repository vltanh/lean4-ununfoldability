module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part01

open CellComplex

def rows : List Attachment := [
  (32, 1562, [0, 1, 2, 3, 4, 5, 6]),
  (33, 1563, [0, 1, 2, 3, 4, 5, 6]),
  (34, 1564, [0, 1, 2, 3, 4, 5, 6]),
  (35, 1565, [0, 1, 2, 3, 4, 5, 6]),
  (36, 1566, [0, 1, 2, 3, 4, 5, 6]),
  (37, 1567, [0, 1, 2, 3, 4, 5, 6]),
  (38, 1568, [0, 1, 2, 3, 4, 5, 6]),
  (39, 1569, [0, 1, 2, 3, 4, 5, 6]),
  (40, 1570, [0, 1, 2, 3, 4, 5, 6]),
  (41, 1571, [0, 1, 2, 3, 4, 5, 6]),
  (42, 1572, [0, 1, 2, 3, 4, 5, 6]),
  (43, 1573, [0, 1, 2, 3, 4, 5, 6]),
  (44, 1545, [0, 1, 2, 3, 4, 5, 6, 7]),
  (45, 1546, [0, 1, 2, 3, 4, 5, 6, 7]),
  (46, 5, [0, 1, 2, 3, 4, 5, 6, 7]),
  (47, 10, [0, 1, 2, 3, 4, 5, 6, 7]),
  (48, 7, [0, 1, 2, 3, 4, 5, 6, 7]),
  (49, 14, [0, 1, 2, 3, 4, 5, 6, 7]),
  (50, 9, [0, 1, 2, 3, 4, 5, 6, 7]),
  (51, 6, [0, 1, 2, 3, 4, 5, 6, 7]),
  (52, 13, [0, 1, 2, 3, 4, 5, 6, 7]),
  (53, 12, [0, 1, 2, 3, 4, 5, 6, 7]),
  (54, 8, [0, 1, 2, 3, 4, 5, 6, 7]),
  (55, 15, [0, 1, 2, 3, 4, 5, 6, 7]),
  (56, 11, [0, 1, 2, 3, 4, 5, 6, 7]),
  (57, 1574, [0, 1, 2, 3, 4, 5, 6, 7]),
  (58, 26, [0, 1, 2, 3, 4, 5, 6, 7]),
  (59, 21, [0, 1, 2, 3, 4, 5, 6, 7]),
  (60, 20, [0, 1, 2, 3, 4, 5, 6, 7]),
  (61, 42, [0, 1, 2, 3, 4, 5, 6, 7]),
  (62, 41, [0, 1, 2, 3, 4, 5, 6, 7]),
  (63, 39, [0, 1, 2, 3, 4, 5, 6, 7])
]

theorem rows_checked : ∀ row ∈ rows,
    AttachmentValid Maps.maps SupportCatalogue.maps row := by
  decide +kernel

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part01
