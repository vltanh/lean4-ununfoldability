module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree5.Witnesses

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree5

open TriangulationSearch

def search_7 : List Tri := sort3 7 1 2 :: (fanL 5)

theorem search_7_checked :
    checkLF 9 5 (fanL 5) (acceptL targets witnessesL hints 9)
      13 (search_7) = true := by
  decide +kernel

end Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree5
