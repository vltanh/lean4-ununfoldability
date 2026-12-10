module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part35

open CellComplex

def rows : List Attachment := [
  (1120, 684, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1121, 980, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1122, 978, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1123, 673, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1124, 603, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1125, 601, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1126, 896, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1127, 597, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1128, 596, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1129, 590, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1130, 820, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1131, 819, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1132, 525, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1133, 521, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1134, 785, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1135, 663, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1136, 661, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1137, 659, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1138, 957, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1139, 951, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1140, 1806, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1141, 576, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1142, 574, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1143, 570, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1144, 814, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1145, 666, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1146, 972, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1147, 971, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1148, 654, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1149, 652, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1150, 650, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1151, 1807, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows_checked : ∀ row ∈ rows,
    AttachmentValid Maps.maps SupportCatalogue.maps row := by
  decide +kernel

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part35
