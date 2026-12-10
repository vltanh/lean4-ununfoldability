module

public import Ununfoldability.Vertex.Minima.Data
public import Ununfoldability.Vertex.Minima.ResidualData

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima

/-- Every residual actually returned by the conservative support replay has
a corresponding weak-hull refinement record. -/
theorem residuals_matched :
    ∀ e ∈ Data.catalogue, ∀ a ∈ e.residuals,
      ∃ r ∈ ResidualData.entries, r.incidence = e.incidence ∧ r.original = a := by
  decide +kernel

end Ununfoldability.Vertex.Minima
