module

public import Ununfoldability.Edge

public section

namespace UnunfoldabilityChallenge

open Ununfoldability

/-- The pyramid with its quadrilateral base intact has no rigid edge-tree net. -/
theorem edgeCounterexample : ¬ RigidEdgeUnfoldable 1 :=
  Ununfoldability.edgeCounterexample

/-- Each positive transverse scaling through one gives a rigid edge-tree obstruction. -/
theorem family_edgeCounterexample (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    ¬ RigidEdgeUnfoldable r :=
  Ununfoldability.family_edgeCounterexample r hr hr1

end UnunfoldabilityChallenge
