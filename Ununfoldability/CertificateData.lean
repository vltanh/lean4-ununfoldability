module

public import Ununfoldability.Data.Part00
public import Ununfoldability.Data.Part01
public import Ununfoldability.Data.Part02
public import Ununfoldability.Data.Part03
public import Ununfoldability.Data.Part04
public import Ununfoldability.Data.Part05
public import Ununfoldability.Data.Part06
public import Ununfoldability.Data.Part07
public import Ununfoldability.Data.Part08
public import Ununfoldability.Data.Part09
public import Ununfoldability.Data.Part10
public import Ununfoldability.Data.Part11
public import Ununfoldability.Data.Part12
public import Ununfoldability.Data.Part13
public import Ununfoldability.Data.Part14
public import Ununfoldability.Data.Part15
public import Ununfoldability.Data.Part16
public import Ununfoldability.Data.Part17
public import Ununfoldability.Data.Part18

@[expose] public section

namespace Ununfoldability.Data

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- A closed cover of the complete normalized real parameter interval. -/
def allCells : List ParameterCell :=
  part00 ++ part01 ++ part02 ++ part03 ++ part04 ++ part05 ++ part06 ++ part07 ++ part08 ++ part09 ++ part10 ++ part11 ++ part12 ++ part13 ++ part14 ++ part15 ++ part16 ++ part17 ++ part18

theorem allCells_checked : ∀ c ∈ allCells, CellChecked c :=
  checked_append part00_checked (checked_append part01_checked (checked_append part02_checked (checked_append part03_checked (checked_append part04_checked (checked_append part05_checked (checked_append part06_checked (checked_append part07_checked (checked_append part08_checked (checked_append part09_checked (checked_append part10_checked (checked_append part11_checked (checked_append part12_checked (checked_append part13_checked (checked_append part14_checked (checked_append part15_checked (checked_append part16_checked (checked_append part17_checked (part18_checked))))))))))))))))))

/-- Endpoints are checked exactly; this is a cover, not a parameter sample. -/
theorem allCells_cover :
    Cover.covers (allCells.map (fun c => c.coefficients.range)) 0 1 = true := by
  decide

theorem canonical_family {r : ℝ} (hlo : 0 ≤ r) (hhi : r ≤ 1) :
    ¬ EdgeUnfoldable r :=
  coveredCells_obstruct allCells_checked allCells_cover hlo hhi

end Ununfoldability.Data
