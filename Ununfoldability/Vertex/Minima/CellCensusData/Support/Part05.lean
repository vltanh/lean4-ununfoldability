module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part05

open CellComplex

def rows : List Attachment := [
  (160, 98, [0, 1, 2, 3, 4, 5, 6, 7]),
  (161, 97, [0, 1, 2, 3, 4, 5, 6, 7]),
  (162, 96, [0, 1, 2, 3, 4, 5, 6, 7]),
  (163, 1604, [0, 1, 2, 3, 4, 5, 6, 7]),
  (164, 95, [0, 1, 2, 3, 4, 5, 6, 7]),
  (165, 94, [0, 1, 2, 3, 4, 5, 6, 7]),
  (166, 88, [0, 1, 2, 3, 4, 5, 6, 7]),
  (167, 87, [0, 1, 2, 3, 4, 5, 6, 7]),
  (168, 85, [0, 1, 2, 3, 4, 5, 6, 7]),
  (169, 83, [0, 1, 2, 3, 4, 5, 6, 7]),
  (170, 1605, [0, 1, 2, 3, 4, 5, 6, 7]),
  (171, 1606, [0, 1, 2, 3, 4, 5, 6, 7]),
  (172, 91, [0, 1, 2, 3, 4, 5, 6, 7]),
  (173, 1607, [0, 1, 2, 3, 4, 5, 6, 7]),
  (174, 1608, [0, 1, 2, 3, 4, 5, 6, 7]),
  (175, 1609, [0, 1, 2, 3, 4, 5, 6, 7]),
  (176, 1610, [0, 1, 2, 3, 4, 5, 6, 7]),
  (177, 1611, [0, 1, 2, 3, 4, 5, 6, 7]),
  (178, 1612, [0, 1, 2, 3, 4, 5, 6, 7]),
  (179, 1613, [0, 1, 2, 3, 4, 5, 6, 7]),
  (180, 1614, [0, 1, 2, 3, 4, 5, 6, 7]),
  (181, 1615, [0, 1, 2, 3, 4, 5, 6, 7]),
  (182, 1616, [0, 1, 2, 3, 4, 5, 6, 7]),
  (183, 1617, [0, 1, 2, 3, 4, 5, 6, 7]),
  (184, 1618, [0, 1, 2, 3, 4, 5, 6, 7]),
  (185, 1619, [0, 1, 2, 3, 4, 5, 6, 7]),
  (186, 1620, [0, 1, 2, 3, 4, 5, 6, 7]),
  (187, 1621, [0, 1, 2, 3, 4, 5, 6, 7]),
  (188, 1622, [0, 1, 2, 3, 4, 5, 6, 7]),
  (189, 1623, [0, 1, 2, 3, 4, 5, 6, 7]),
  (190, 1624, [0, 1, 2, 3, 4, 5, 6, 7]),
  (191, 1625, [0, 1, 2, 3, 4, 5, 6, 7])
]

theorem rows_checked : ∀ row ∈ rows,
    AttachmentValid Maps.maps SupportCatalogue.maps row := by
  decide +kernel

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part05
