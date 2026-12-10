module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Tauto

@[expose] public section

/-!
# The eight-face local obstruction disconnects every retained dual graph

The original faces, in the coordinate certificate's order, are
`045`, `1267`, `367`, `0364`, `0375`, `157`, `1245`, `246`.
The quadrilateral faces split into the two pairs `{3,4}` and `{1,6}`.
Their original direct adjacencies stay within these pairs.

Each triangular face has two spoke adjacencies to one quadrilateral pair
and a central-edge adjacency to the other pair. At either central corner,
retaining the central edge and that corner's spoke joins a sector consisting
of two quadrilaterals and the triangle. The geometric proof establishes
that this sector has angle greater than a full turn. `BadSector` lists
exactly the eight corresponding pairs of retained dual edges.

The theorem below is entirely combinatorial. It proves that *every*
connected subgraph of the actual finite dual graph contains one of these
bad pairs. It does not assume a cut tree, enumerate spanning trees, or
assume ununfoldability. Under the negation of `BadSector`, a two-coloring
is preserved by every retained edge, while quadrilaterals 3 and 1 receive
different colors.

The coordinate realization, polygon convexity, and implication from a bad
sector to actual interior overlap are not formalized in this module.
They are separate geometric obligations. This source is an uncompiled
Lean draft: no Lean, Lake, build, elaboration, or kernel check was run.
-/

namespace Ununfoldability.Edge.ConvexFacedEight

abbrev Vertex := Fin 8
abbrev Face := Fin 8

/-- The actual original face cycles; the four quadrilaterals are intact. -/
def faceCycle : Face → List Vertex := ![
  [0, 4, 5], [1, 2, 6, 7], [3, 6, 7], [0, 3, 6, 4],
  [0, 3, 7, 5], [1, 5, 7], [1, 2, 4, 5], [2, 4, 6]]

/-- Consecutive pairs, including the closing boundary edge. -/
def faceBoundaryPairs (f : Face) : List (Vertex × Vertex) :=
  let c := faceCycle f
  c.zip (c.drop 1 ++ c.take 1)

/-- An unoriented original edge in the specified face cycle. -/
def hasBoundaryEdge (f : Face) (u v : Vertex) : Prop :=
  (u, v) ∈ faceBoundaryPairs f ∨ (v, u) ∈ faceBoundaryPairs f

instance (f : Face) (u v : Vertex) : Decidable (hasBoundaryEdge f u v) := by
  unfold hasBoundaryEdge
  infer_instance

/-- One orientation of the fourteen original dual edges. -/
def forwardAdj (f g : Face) : Prop :=
  (f = 0 ∧ g = 3) ∨ (f = 0 ∧ g = 4) ∨ (f = 0 ∧ g = 6) ∨
  (f = 1 ∧ g = 2) ∨ (f = 1 ∧ g = 5) ∨ (f = 1 ∧ g = 6) ∨
  (f = 1 ∧ g = 7) ∨ (f = 2 ∧ g = 3) ∨ (f = 2 ∧ g = 4) ∨
  (f = 3 ∧ g = 4) ∨ (f = 3 ∧ g = 7) ∨ (f = 4 ∧ g = 5) ∨
  (f = 5 ∧ g = 6) ∨ (f = 6 ∧ g = 7)

def originalAdj (f g : Face) : Prop := forwardAdj f g ∨ forwardAdj g f

instance (f g : Face) : Decidable (originalAdj f g) := by
  unfold originalAdj forwardAdj
  infer_instance

/-- The explicit dual adjacency agrees with the original whole-edge cycles.
This is a small finite incidence check, not a geometric overlap check. -/
theorem originalAdj_iff_common_boundary_edge (f g : Face) :
    originalAdj f g ↔
      f ≠ g ∧ ∃ u v : Vertex, u ≠ v ∧ hasBoundaryEdge f u v ∧ hasBoundaryEdge g u v := by
  fin_cases f <;> fin_cases g <;> decide

/-- The eight forbidden retained-edge pairs, two at each triangular face.
For example `Adj 0 6` retains central edge 45, and `Adj 0 3` retains
spoke 04. Together they join faces 6, 0, 3 at original vertex 4. -/
def BadSector (G : SimpleGraph Face) : Prop :=
  (G.Adj 0 6 ∧ G.Adj 0 3) ∨ (G.Adj 0 6 ∧ G.Adj 0 4) ∨
  (G.Adj 2 1 ∧ G.Adj 2 3) ∨ (G.Adj 2 1 ∧ G.Adj 2 4) ∨
  (G.Adj 5 4 ∧ G.Adj 5 1) ∨ (G.Adj 5 4 ∧ G.Adj 5 6) ∨
  (G.Adj 7 3 ∧ G.Adj 7 1) ∨ (G.Adj 7 3 ∧ G.Adj 7 6)

/-- Quadrilaterals 1 and 6 have color `True`; quadrilaterals 3 and 4 have
color `False`. A triangle joins the color of its central neighbor if that
hinge is retained, and otherwise the color of its two spoke neighbors. -/
def side (G : SimpleGraph Face) : Face → Prop := ![
  G.Adj 0 6, True, G.Adj 2 1, False, False, ¬ G.Adj 5 4, True, ¬ G.Adj 7 3]

/-- Every permitted retained edge preserves the two-coloring. -/
theorem adj_preserves_side (G : SimpleGraph Face)
    (hsub : ∀ ⦃f g⦄, G.Adj f g → originalAdj f g)
    (hlocal : ¬ BadSector G) {f g : Face} (hfg : G.Adj f g) :
    side G f ↔ side G g := by
  have horiginal := hsub hfg
  have hgf : G.Adj g f := G.symm hfg
  unfold BadSector at hlocal
  fin_cases f <;> fin_cases g <;>
    simp [originalAdj, forwardAdj, side] at horiginal ⊢ <;> tauto

/-- Color preservation propagates along every retained walk. -/
theorem reachable_preserves_side (G : SimpleGraph Face)
    (hsub : ∀ ⦃f g⦄, G.Adj f g → originalAdj f g)
    (hlocal : ¬ BadSector G) {f g : Face} (hfg : G.Reachable f g) :
    side G f ↔ side G g := by
  have hp := (SimpleGraph.reachable_iff_reflTransGen (G := G) f g).mp hfg
  induction hp with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (adj_preserves_side G hsub hlocal hstep)

/-- The two quadrilateral pairs cannot be connected without a bad sector. -/
theorem not_reachable_three_one (G : SimpleGraph Face)
    (hsub : ∀ ⦃f g⦄, G.Adj f g → originalAdj f g)
    (hlocal : ¬ BadSector G) : ¬ G.Reachable 3 1 := by
  intro hp
  have hc := reachable_preserves_side G hsub hlocal hp
  simpa [side] using hc

/-- This conclusion covers arbitrary retained graphs, including cycles. -/
theorem not_connected_of_no_badSector (G : SimpleGraph Face)
    (hsub : ∀ ⦃f g⦄, G.Adj f g → originalAdj f g)
    (hlocal : ¬ BadSector G) : ¬ G.Connected := by
  intro hc
  exact not_reachable_three_one G hsub hlocal (hc.preconnected 3 1)

/-- Every connected original-edge dual graph contains one of the eight
specified local sectors. The geometric angle lemma converts such a sector
into interior overlap; that geometric bridge is not assumed or proved here. -/
theorem connected_has_badSector (G : SimpleGraph Face)
    (hsub : ∀ ⦃f g⦄, G.Adj f g → originalAdj f g)
    (hc : G.Connected) : BadSector G := by
  by_contra hn
  exact not_connected_of_no_badSector G hsub hn hc

end Ununfoldability.Edge.ConvexFacedEight
