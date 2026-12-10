module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part00

open CellComplex

def rows : List Attachment := [
  (0, 1533, [0, 1, 2, 3]),
  (1, 1534, [0, 1, 2, 3, 4]),
  (2, 1535, [0, 1, 2, 3, 4]),
  (3, 1536, [0, 1, 2, 3, 4, 5]),
  (4, 1537, [0, 1, 2, 3, 4, 5]),
  (5, 1538, [0, 1, 2, 3, 4, 5]),
  (6, 1539, [0, 1, 2, 3, 4, 5]),
  (7, 1540, [0, 1, 2, 3, 4, 5]),
  (8, 1541, [0, 1, 2, 3, 4, 5]),
  (9, 1542, [0, 1, 2, 3, 4, 5]),
  (10, 1543, [0, 1, 2, 3, 4, 5, 6]),
  (11, 1544, [0, 1, 2, 3, 4, 5, 6]),
  (12, 1547, [0, 1, 2, 3, 4, 5, 6]),
  (13, 2, [0, 1, 2, 3, 4, 5, 6]),
  (14, 1, [0, 1, 2, 3, 4, 5, 6]),
  (15, 0, [0, 1, 2, 3, 4, 5, 6]),
  (16, 1548, [0, 1, 2, 3, 4, 5, 6]),
  (17, 1549, [0, 1, 2, 3, 4, 5, 6]),
  (18, 3, [0, 1, 2, 3, 4, 5, 6]),
  (19, 4, [0, 1, 2, 3, 4, 5, 6]),
  (20, 1550, [0, 1, 2, 3, 4, 5, 6]),
  (21, 1551, [0, 1, 2, 3, 4, 5, 6]),
  (22, 1552, [0, 1, 2, 3, 4, 5, 6]),
  (23, 1553, [0, 1, 2, 3, 4, 5, 6]),
  (24, 1554, [0, 1, 2, 3, 4, 5, 6]),
  (25, 1555, [0, 1, 2, 3, 4, 5, 6]),
  (26, 1556, [0, 1, 2, 3, 4, 5, 6]),
  (27, 1557, [0, 1, 2, 3, 4, 5, 6]),
  (28, 1558, [0, 1, 2, 3, 4, 5, 6]),
  (29, 1559, [0, 1, 2, 3, 4, 5, 6]),
  (30, 1560, [0, 1, 2, 3, 4, 5, 6]),
  (31, 1561, [0, 1, 2, 3, 4, 5, 6])
]

theorem rows_checked : ∀ row ∈ rows,
    AttachmentValid Maps.maps SupportCatalogue.maps row := by
  decide +kernel

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part00
