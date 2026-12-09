module

public import Ununfoldability.Edge.Data.Part00
public import Ununfoldability.Edge.Data.Part01
public import Ununfoldability.Edge.Data.Part02
public import Ununfoldability.Edge.Data.Part03
public import Ununfoldability.Edge.Data.Part04
public import Ununfoldability.Edge.Data.Part05
public import Ununfoldability.Edge.Data.Part06
public import Ununfoldability.Edge.Data.Part07
public import Ununfoldability.Edge.Data.Part08
public import Ununfoldability.Edge.Data.Part09
public import Ununfoldability.Edge.Data.Part10
public import Ununfoldability.Edge.Data.Part11
public import Ununfoldability.Edge.Data.Part12
public import Ununfoldability.Edge.Data.Part13
public import Ununfoldability.Edge.Data.Part14
public import Ununfoldability.Edge.Data.Part15
public import Ununfoldability.Edge.Data.Part16
public import Ununfoldability.Edge.Data.Part17
public import Ununfoldability.Edge.Data.Part18

@[expose] public section

namespace Ununfoldability.Data

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- A closed cover of the complete normalized real parameter interval. -/
def allCells : List ParameterCell :=
  part00 ++ part01 ++ part02 ++ part03 ++ part04 ++ part05 ++ part06 ++ part07 ++
    part08 ++ part09 ++ part10 ++ part11 ++ part12 ++ part13 ++ part14 ++ part15 ++
    part16 ++ part17 ++ part18

theorem allCells_checked : ∀ c ∈ allCells, CellChecked c := by
  unfold allCells
  apply checked_append part00_checked
  apply checked_append part01_checked
  apply checked_append part02_checked
  apply checked_append part03_checked
  apply checked_append part04_checked
  apply checked_append part05_checked
  apply checked_append part06_checked
  apply checked_append part07_checked
  apply checked_append part08_checked
  apply checked_append part09_checked
  apply checked_append part10_checked
  apply checked_append part11_checked
  apply checked_append part12_checked
  apply checked_append part13_checked
  apply checked_append part14_checked
  apply checked_append part15_checked
  apply checked_append part16_checked
  apply checked_append part17_checked
  exact part18_checked

/-- The closed rational cells cover the unit interval. -/
theorem allCells_cover :
    Cover.covers (allCells.map (fun c => c.coefficients.range)) 0 1 = true := by
  decide +kernel

theorem canonical_family {r : ℝ} (hlo : 0 ≤ r) (hhi : r ≤ 1) :
    ¬ EdgeUnfoldable r :=
  coveredCells_obstruct allCells_checked allCells_cover hlo hhi

end Ununfoldability.Data
