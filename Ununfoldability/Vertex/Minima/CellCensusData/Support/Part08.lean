module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part08

open CellComplex

def rows : List Attachment := [
  (256, 1690, [0, 1, 2, 3, 4, 5, 6, 7]),
  (257, 1691, [0, 1, 2, 3, 4, 5, 6, 7]),
  (258, 1692, [0, 1, 2, 3, 4, 5, 6, 7]),
  (259, 1693, [0, 1, 2, 3, 4, 5, 6, 7]),
  (260, 1694, [0, 1, 2, 3, 4, 5, 6, 7]),
  (261, 1695, [0, 1, 2, 3, 4, 5, 6, 7]),
  (262, 1696, [0, 1, 2, 3, 4, 5, 6, 7]),
  (263, 1697, [0, 1, 2, 3, 4, 5, 6, 7]),
  (264, 1698, [0, 1, 2, 3, 4, 5, 6, 7]),
  (265, 1699, [0, 1, 2, 3, 4, 5, 6, 7]),
  (266, 1700, [0, 1, 2, 3, 4, 5, 6, 7]),
  (267, 1701, [0, 1, 2, 3, 4, 5, 6, 7]),
  (268, 1702, [0, 1, 2, 3, 4, 5, 6, 7]),
  (269, 1703, [0, 1, 2, 3, 4, 5, 6, 7]),
  (270, 1704, [0, 1, 2, 3, 4, 5, 6, 7]),
  (271, 1705, [0, 1, 2, 3, 4, 5, 6, 7]),
  (272, 1706, [0, 1, 2, 3, 4, 5, 6, 7]),
  (273, 1707, [0, 1, 2, 3, 4, 5, 6, 7]),
  (274, 1708, [0, 1, 2, 3, 4, 5, 6, 7]),
  (275, 1709, [0, 1, 2, 3, 4, 5, 6, 7]),
  (276, 1710, [0, 1, 2, 3, 4, 5, 6, 7]),
  (277, 1711, [0, 1, 2, 3, 4, 5, 6, 7]),
  (278, 1712, [0, 1, 2, 3, 4, 5, 6, 7]),
  (279, 1713, [0, 1, 2, 3, 4, 5, 6, 7]),
  (280, 1714, [0, 1, 2, 3, 4, 5, 6, 7]),
  (281, 1715, [0, 1, 2, 3, 4, 5, 6, 7]),
  (282, 1716, [0, 1, 2, 3, 4, 5, 6, 7]),
  (283, 1717, [0, 1, 2, 3, 4, 5, 6, 7]),
  (284, 1718, [0, 1, 2, 3, 4, 5, 6, 7]),
  (285, 1719, [0, 1, 2, 3, 4, 5, 6, 7]),
  (286, 1720, [0, 1, 2, 3, 4, 5, 6, 7]),
  (287, 1721, [0, 1, 2, 3, 4, 5, 6, 7])
]

theorem rows_checked : ∀ row ∈ rows,
    AttachmentValid Maps.maps SupportCatalogue.maps row := by
  decide +kernel

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part08
