module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order6Degree5.Witnesses

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order6Degree5

open TriangulationSearch

def search_4 : TriangulationSearch.Complex := insert {4, 1, 2} (fan 5)

theorem search_4_checked :
    check 6 5 (fan 5) (accept targets witnesses 6)
      7 (search_4) = true := by
  decide +kernel

end Ununfoldability.Vertex.Minima.TriangulationData.Order6Degree5
