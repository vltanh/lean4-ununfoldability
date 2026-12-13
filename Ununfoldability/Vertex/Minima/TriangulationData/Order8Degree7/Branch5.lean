module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree7.Witnesses

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree7

open TriangulationSearch

def search_5 : List Tri := sort3 5 1 2 :: (fanL 7)

theorem search_5_checked :
    checkLF 8 7 (fanL 7) (acceptL targets witnessesL hints 8)
      11 (search_5) = true := by
  decide +kernel

end Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree7
