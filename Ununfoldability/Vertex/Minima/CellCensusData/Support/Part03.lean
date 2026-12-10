module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part03

open CellComplex

def rows : List Attachment := [
  (96, 38, [0, 1, 2, 3, 4, 5, 6, 7]),
  (97, 37, [0, 1, 2, 3, 4, 5, 6, 7]),
  (98, 48, [0, 1, 2, 3, 4, 5, 6, 7]),
  (99, 1580, [0, 1, 2, 3, 4, 5, 6, 7]),
  (100, 78, [0, 1, 2, 3, 4, 5, 6, 7]),
  (101, 74, [0, 1, 2, 3, 4, 5, 6, 7]),
  (102, 72, [0, 1, 2, 3, 4, 5, 6, 7]),
  (103, 71, [0, 1, 2, 3, 4, 5, 6, 7]),
  (104, 70, [0, 1, 2, 3, 4, 5, 6, 7]),
  (105, 1581, [0, 1, 2, 3, 4, 5, 6, 7]),
  (106, 62, [0, 1, 2, 3, 4, 5, 6, 7]),
  (107, 1582, [0, 1, 2, 3, 4, 5, 6, 7]),
  (108, 1583, [0, 1, 2, 3, 4, 5, 6, 7]),
  (109, 1584, [0, 1, 2, 3, 4, 5, 6, 7]),
  (110, 1585, [0, 1, 2, 3, 4, 5, 6, 7]),
  (111, 54, [0, 1, 2, 3, 4, 5, 6, 7]),
  (112, 53, [0, 1, 2, 3, 4, 5, 6, 7]),
  (113, 52, [0, 1, 2, 3, 4, 5, 6, 7]),
  (114, 1586, [0, 1, 2, 3, 4, 5, 6, 7]),
  (115, 1587, [0, 1, 2, 3, 4, 5, 6, 7]),
  (116, 1588, [0, 1, 2, 3, 4, 5, 6, 7]),
  (117, 1589, [0, 1, 2, 3, 4, 5, 6, 7]),
  (118, 1590, [0, 1, 2, 3, 4, 5, 6, 7]),
  (119, 86, [0, 1, 2, 3, 4, 5, 6, 7]),
  (120, 84, [0, 1, 2, 3, 4, 5, 6, 7]),
  (121, 82, [0, 1, 2, 3, 4, 5, 6, 7]),
  (122, 79, [0, 1, 2, 3, 4, 5, 6, 7]),
  (123, 77, [0, 1, 2, 3, 4, 5, 6, 7]),
  (124, 1591, [0, 1, 2, 3, 4, 5, 6, 7]),
  (125, 93, [0, 1, 2, 3, 4, 5, 6, 7]),
  (126, 1592, [0, 1, 2, 3, 4, 5, 6, 7]),
  (127, 92, [0, 1, 2, 3, 4, 5, 6, 7])
]

theorem rows_checked : ∀ row ∈ rows,
    AttachmentValid Maps.maps SupportCatalogue.maps row := by
  decide +kernel

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part03
