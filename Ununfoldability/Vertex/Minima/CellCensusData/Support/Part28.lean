module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part28

open CellComplex

def rows : List Attachment := [
  (896, 471, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (897, 771, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (898, 469, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (899, 1778, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (900, 770, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (901, 467, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (902, 907, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (903, 906, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (904, 905, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (905, 891, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (906, 872, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (907, 869, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (908, 586, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (909, 553, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (910, 551, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (911, 548, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (912, 839, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (913, 837, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (914, 835, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (915, 834, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (916, 545, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (917, 537, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (918, 536, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (919, 487, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (920, 781, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (921, 483, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (922, 1779, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (923, 478, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (924, 477, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (925, 476, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (926, 473, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (927, 472, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows_checked : ∀ row ∈ rows,
    AttachmentValid Maps.maps SupportCatalogue.maps row := by
  decide +kernel

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part28
