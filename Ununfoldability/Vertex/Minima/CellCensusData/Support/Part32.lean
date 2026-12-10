module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part32

open CellComplex

def rows : List Attachment := [
  (1024, 1792, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1025, 903, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1026, 902, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1027, 600, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1028, 895, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1029, 893, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1030, 886, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1031, 883, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1032, 882, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1033, 881, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1034, 598, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1035, 880, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1036, 879, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1037, 595, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1038, 594, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1039, 1793, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1040, 589, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1041, 874, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1042, 587, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1043, 1794, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1044, 584, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1045, 1795, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1046, 581, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1047, 577, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1048, 862, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1049, 575, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1050, 861, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1051, 573, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1052, 1796, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1053, 569, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1054, 568, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1055, 566, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows_checked : ∀ row ∈ rows,
    AttachmentValid Maps.maps SupportCatalogue.maps row := by
  decide +kernel

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part32
