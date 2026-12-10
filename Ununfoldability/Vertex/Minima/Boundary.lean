module

public import Ununfoldability.Vertex.Minima.Certificate

@[expose] public section

/-!
# Original cyclic boundary edges

This small shared definition keeps finite incidence and local noninterlacing
checks independent of the geometric and numerical counting imports.
-/

namespace Ununfoldability.Vertex.Minima.Incidence

/-- Original undirected edges of a cyclic face boundary. The empty cycle
has no boundary edges; accepted cycles have length at least three. -/
def boundaryEdges (cycle : List Nat) : List Pair :=
  (List.range cycle.length).map fun i =>
    orderedPair (cycle.getD i 0)
      (cycle.getD ((i + 1) % cycle.length) 0)

end Ununfoldability.Vertex.Minima.Incidence
