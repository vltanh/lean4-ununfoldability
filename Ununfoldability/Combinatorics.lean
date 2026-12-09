module

public import Ununfoldability.Definitions

@[expose] public section

/-!
# Exhaustion of retained dual spanning trees

The table follows lexicographic combinations of four edges from `dualEdges`,
exactly the order of the independent certificate generator. Its use in the
proof does not trust that generator: finite kernel reduction checks validity,
coverage, and the cardinality of the complete set of parent functions.

No Lean command has been executed on this draft.
-/

namespace Ununfoldability

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- All valid parent functions, independently of the explicit table. -/
def validParents : Finset Parents := Finset.univ.filter TreeValid

@[simp] theorem mem_validParents (p : Parents) :
    p ∈ validParents ↔ TreeValid p := by
  simp [validParents]

/-- The wheel-shaped dual graph has exactly forty-five spanning trees. -/
theorem validParents_card : validParents.card = 45 := by
  decide

/-- Explicit tree order used by the certificate rows. -/
def treeTable : Fin 45 → Parents :=
  ![![0, 0, 0, 0],
    ![0, 0, 0, 1],
    ![0, 0, 0, 3],
    ![0, 0, 2, 0],
    ![0, 0, 4, 0],
    ![0, 0, 2, 1],
    ![0, 0, 4, 1],
    ![0, 0, 2, 3],
    ![0, 1, 0, 0],
    ![0, 3, 0, 0],
    ![0, 1, 0, 1],
    ![0, 1, 0, 3],
    ![0, 3, 0, 1],
    ![0, 3, 0, 3],
    ![0, 1, 2, 0],
    ![0, 1, 4, 0],
    ![0, 3, 4, 0],
    ![0, 1, 2, 1],
    ![0, 1, 4, 1],
    ![0, 1, 2, 3],
    ![0, 3, 4, 1],
    ![2, 0, 0, 0],
    ![4, 0, 0, 0],
    ![2, 0, 0, 1],
    ![2, 0, 0, 3],
    ![4, 0, 0, 3],
    ![2, 0, 2, 0],
    ![2, 0, 4, 0],
    ![4, 0, 2, 0],
    ![4, 0, 4, 0],
    ![2, 0, 2, 1],
    ![2, 0, 4, 1],
    ![2, 0, 2, 3],
    ![4, 0, 2, 3],
    ![4, 1, 0, 0],
    ![2, 3, 0, 0],
    ![4, 3, 0, 0],
    ![2, 3, 0, 1],
    ![4, 1, 0, 3],
    ![2, 3, 0, 3],
    ![4, 3, 0, 3],
    ![4, 1, 2, 0],
    ![4, 1, 4, 0],
    ![2, 3, 4, 0],
    ![4, 3, 4, 0]]

theorem treeTable_valid : ∀ i : Fin 45, TreeValid (treeTable i) := by
  decide

/-- Every valid dual tree occurs in the table; no geometric restriction was
used to discard a tree. -/
theorem treeTable_complete :
    ∀ p : Parents, TreeValid p → ∃ i : Fin 45, treeTable i = p := by
  decide

theorem treeTable_injective : Function.Injective treeTable := by
  decide

/-- The table's edge orientation identifies three distinct child vertices. -/
theorem hinge_distinct : ∀ pf cf : Face, adjacent pf cf → cf ≠ 0 →
    let h := hinge pf cf
    h.1 ≠ h.2.1 ∧ h.1 ≠ h.2.2 ∧ h.2.1 ≠ h.2.2 := by
  decide

/-- Both endpoints of every admissible hinge lie on the parent face. -/
theorem hinge_on_parent : ∀ pf cf : Face, adjacent pf cf → cf ≠ 0 →
    let h := hinge pf cf
    h.1 ∈ faceVertices pf ∧ h.2.1 ∈ faceVertices pf := by
  decide

/-- The hinge endpoints and third vertex are precisely the child face. -/
theorem hinge_child_membership : ∀ pf cf : Face, adjacent pf cf → cf ≠ 0 →
    ∀ v : Vertex, v ∈ faceVertices cf ↔
      v = (hinge pf cf).1 ∨ v = (hinge pf cf).2.1 ∨
        v = (hinge pf cf).2.2 := by
  decide

end Ununfoldability
