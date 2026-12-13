module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order6Degree5.Witnesses

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order6Degree5

open TriangulationSearch

def search_5 : List Tri := sort3 5 1 2 :: (fanL 5)

theorem search_5_checked :
    checkL 6 5 (fanL 5) (acceptL targets witnesses hints 6)
      7 (search_5) = true := by
  decide +kernel

end Ununfoldability.Vertex.Minima.TriangulationData.Order6Degree5
