module

public import Ununfoldability.CertificateData
public import Ununfoldability.Bridge

@[expose] public section

/-!
# A five-face edge-ununfoldable pyramid

The proof concerns freely chosen rigid face placements, not merely the output
of a numerical development program. The geometric bridge proves uniqueness of
each outward rigid attachment. Exact rational certificates then give an open
interior overlap for every dual spanning tree and every real parameter in the
specified interval.

All proof terms are intended for Lean's kernel. No external program is called
from this source. This is an uncompiled draft: no Lean, Lake, CI, Comparator,
or independent-kernel execution has been performed.
-/

namespace Ununfoldability

/-- Every positive normalized parameter through one gives an obstruction to
all rigid edge-tree unfoldings of the specified five intact faces. The physical
vertices are `(x, sqrt r * y, sqrt r * z)` from `originalVertex`. -/
theorem family_edgeCounterexample (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    ¬ RigidEdgeUnfoldable r :=
  not_rigidEdgeUnfoldable_of_not_edgeUnfoldable hr
    (Data.canonical_family hr.le hr1)

/-- The integer-coordinate pyramid A=(0,0,0), B=(35,0,0), C=(29,1,0),
D=(100,7,0), P=(37,1,3), with ABCD kept as one face, has no nonoverlapping
rigid edge-tree unfolding. -/
theorem edgeCounterexample : ¬ RigidEdgeUnfoldable 1 :=
  family_edgeCounterexample 1 (by norm_num) (by norm_num)

/-- Parameterization of the unbounded longitudinal family. A uniform rescaling
by `n` changes the normalized physical vertices to
`(0,0,0),(35n,0,0),(29n,1,0),(100n,7,0),(37n,1,3)`.
The theorem records the obstruction at its normalized parameter. -/
theorem stretched_edgeCounterexample (n : ℝ) (hn : 1 ≤ n) :
    ¬ RigidEdgeUnfoldable ((1 / n) ^ 2) := by
  have hnpos : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have hinv : 0 < 1 / n := one_div_pos.mpr hnpos
  have hinvle : 1 / n ≤ 1 := by
    apply (div_le_iff₀ hnpos).2
    simpa only [one_mul] using hn
  have hsq : (1 / n) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hinv.le (sub_nonneg.mpr hinvle)]
  exact family_edgeCounterexample ((1 / n) ^ 2) (sq_pos_of_pos hinv) hsq

end Ununfoldability
