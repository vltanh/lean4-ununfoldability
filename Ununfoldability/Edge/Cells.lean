module

public import Ununfoldability.Edge.Development
public import Ununfoldability.Edge.Combinatorics
public import Ununfoldability.Edge.Cover

@[expose] public section

/-!
# From a finite family certificate to a universal real statement

Each cell contains four square-root enclosures and one rational overlap point
for each of the forty-five trees. No overlap conclusion occurs in the geometric
definitions. Every certificate assertion is a decidable rational inequality.
-/

namespace Ununfoldability

open Ununfoldability.Interval Development

structure OverlapWitness where
  left : Fin 6
  right : Fin 6
  point : QPoint

structure ParameterCell where
  coefficients : CellCoefficients
  witnesses : Fin 45 → OverlapWitness

def CellChecked (cell : ParameterCell) : Prop :=
  CoefficientsChecked cell.coefficients ∧
    ∀ i : Fin 45,
      let w := cell.witnesses i
      RowChecked cell.coefficients (treeTable i) w.left w.right w.point

instance (cell : ParameterCell) : Decidable (CellChecked cell) :=
  inferInstanceAs (Decidable
    (CoefficientsChecked cell.coefficients ∧
      ∀ i : Fin 45,
        let w := cell.witnesses i
        RowChecked cell.coefficients (treeTable i) w.left w.right w.point))

theorem checkedCell_obstructs {cell : ParameterCell} (hc : CellChecked cell)
    {r : ℝ} (hr : Contains cell.coefficients.range r) :
    ¬ EdgeUnfoldable r := by
  rintro ⟨p, hp, hnet⟩
  obtain ⟨i, hi⟩ := treeTable_complete p hp
  subst p
  exact row_not_nonOverlapping (treeTable_valid i) hc.1 hr (hc.2 i) hnet

theorem checked_cons {cell : ParameterCell} {rest : List ParameterCell}
    (hcell : CellChecked cell) (hrest : ∀ c ∈ rest, CellChecked c) :
    ∀ c ∈ cell :: rest, CellChecked c := by
  intro c hc
  rcases List.mem_cons.mp hc with h | h
  · simpa only [h] using hcell
  · exact hrest c h

theorem checked_nil : ∀ c ∈ ([] : List ParameterCell), CellChecked c := by
  simp

theorem checked_append {a b : List ParameterCell}
    (ha : ∀ c ∈ a, CellChecked c) (hb : ∀ c ∈ b, CellChecked c) :
    ∀ c ∈ a ++ b, CellChecked c := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact ha c h
  · exact hb c h

theorem coveredCells_obstruct {cells : List ParameterCell}
    (hchecked : ∀ c ∈ cells, CellChecked c)
    (hcover : Cover.covers (cells.map (fun c => c.coefficients.range)) 0 1 = true)
    {r : ℝ} (hlo : 0 ≤ r) (hhi : r ≤ 1) : ¬ EdgeUnfoldable r := by
  obtain ⟨box, hbox, hr⟩ := Cover.covers_sound hcover
    (by simpa only [Rat.cast_zero] using hlo)
    (by simpa only [Rat.cast_one] using hhi)
  obtain ⟨cell, hcell, heq⟩ := List.mem_map.mp hbox
  rw [← heq] at hr
  exact checkedCell_obstructs (hchecked cell hcell) hr

end Ununfoldability
