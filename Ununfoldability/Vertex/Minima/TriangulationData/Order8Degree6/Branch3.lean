module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree6.Witnesses

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree6

open TriangulationSearch

def search_3 : List Tri := sort3 3 1 2 :: (fanL 6)

theorem search_3_checked :
    checkLF 8 6 (fanL 6) (acceptL targets witnessesL hints 8)
      11 (search_3) = true := by
  decide +kernel

end Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree6
