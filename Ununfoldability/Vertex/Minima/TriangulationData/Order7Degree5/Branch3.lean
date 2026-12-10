module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree5.Witnesses

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree5

open TriangulationSearch

def search_3 : TriangulationSearch.Complex := insert {3, 1, 2} (fan 5)

theorem search_3_checked :
    check 7 5 (fan 5) (accept targets witnesses 7)
      9 (search_3) = true := by
  decide +kernel

end Ununfoldability.Vertex.Minima.TriangulationData.Order7Degree5
