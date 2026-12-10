module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Tauto

@[expose] public section

/-!
# The seven-vertex, eight-face local obstruction

The original faces, in the coordinate certificate's order, are
`0145`, `2364`, `235`, `245`, `356`, `056`, `016`, `146`.
The first two faces are quadrilaterals and all other faces are triangles.

Seven particular connected sectors at vertices 4, 5, and 6 have angle
greater than a full turn in the integer-coordinate realization. Their
retained dual edges are listed in `BadSector`. This module proves that
every connected subgraph of the original dual graph contains one of the
seven sectors. It uses a two-coloring rather than spanning-tree enumeration
or a primal cut-tree hypothesis. The additional excessive sector found
during discovery, at vertex 6 with faces `{1,4,7}`, is not needed.

The coordinate realization, convexity of its original polygons, and the
implication from these retained sectors to actual planar interior overlap
are separate geometric obligations. In particular, no geometric
ununfoldability predicate occurs among this module's assumptions.

This source is an uncompiled Lean draft: no Lean, Lake, build, elaboration,
or kernel check was run.
-/

namespace Ununfoldability.Edge.ConvexFacedSevenVertex

abbrev Vertex := Fin 7
abbrev Face := Fin 8

/-- The original polygon boundary cycles; the quadrilaterals stay intact. -/
def faceCycle : Face → List Vertex := ![
  [0, 1, 4, 5], [2, 3, 6, 4], [2, 3, 5], [2, 4, 5],
  [3, 5, 6], [0, 5, 6], [0, 1, 6], [1, 4, 6]]

/-- Consecutive pairs, including the closing edge of each face. -/
def faceBoundaryPairs (f : Face) : List (Vertex × Vertex) :=
  let c := faceCycle f
  c.zip (c.drop 1 ++ c.take 1)

/-- Unoriented whole-edge membership in the actual face boundary. -/
def hasBoundaryEdge (f : Face) (u v : Vertex) : Prop :=
  (u, v) ∈ faceBoundaryPairs f ∨ (v, u) ∈ faceBoundaryPairs f

instance (f : Face) (u v : Vertex) : Decidable (hasBoundaryEdge f u v) := by
  unfold hasBoundaryEdge
  infer_instance

/-- One orientation of the thirteen original dual edges. -/
def forwardAdj (f g : Face) : Prop :=
  (f = 0 ∧ g = 3) ∨ (f = 0 ∧ g = 5) ∨ (f = 0 ∧ g = 6) ∨
  (f = 0 ∧ g = 7) ∨ (f = 1 ∧ g = 2) ∨ (f = 1 ∧ g = 3) ∨
  (f = 1 ∧ g = 4) ∨ (f = 1 ∧ g = 7) ∨ (f = 2 ∧ g = 3) ∨
  (f = 2 ∧ g = 4) ∨ (f = 4 ∧ g = 5) ∨ (f = 5 ∧ g = 6) ∨
  (f = 6 ∧ g = 7)

def originalAdj (f g : Face) : Prop := forwardAdj f g ∨ forwardAdj g f

instance (f g : Face) : Decidable (originalAdj f g) := by
  unfold originalAdj forwardAdj
  infer_instance

/-- This is a finite incidence check of the stated original face cycles. -/
theorem originalAdj_iff_common_boundary_edge (f g : Face) :
    originalAdj f g ↔
      f ≠ g ∧ ∃ u v : Vertex, u ≠ v ∧ hasBoundaryEdge f u v ∧ hasBoundaryEdge g u v := by
  fin_cases f <;> fin_cases g <;> decide

/-- The seven forbidden connected sectors, in this order:
* at vertex 4: face paths `0–7–1` and `0–3–1`;
* at vertex 5: face paths `0–3–2` and `0–5–4–2`;
* at vertex 6: face paths `1–7–6`, `1–4–5`, and `4–5–6`.

Each conjunction states only that the original hinges along that path are
retained. The angle/overlap claim is deliberately not part of this
combinatorial definition. -/
def BadSector (G : SimpleGraph Face) : Prop :=
  (G.Adj 0 7 ∧ G.Adj 1 7) ∨
  (G.Adj 0 3 ∧ G.Adj 1 3) ∨
  (G.Adj 0 3 ∧ G.Adj 2 3) ∨
  (G.Adj 0 5 ∧ G.Adj 2 4 ∧ G.Adj 4 5) ∨
  (G.Adj 1 7 ∧ G.Adj 6 7) ∨
  (G.Adj 1 4 ∧ G.Adj 4 5) ∨
  (G.Adj 4 5 ∧ G.Adj 5 6)

/-- Faces 0 and 6 are on one side; faces 1 and 2 are on the other.
The remaining colors are determined by the indicated retained hinges.
The four-face sector in `BadSector` is what prevents the path through
faces 5 and 4 from crossing between the two sides. -/
def side (G : SimpleGraph Face) : Face → Prop := ![
  False, True, True, ¬ G.Adj 0 3,
  ¬ G.Adj 4 5 ∨ G.Adj 2 4, G.Adj 4 5 ∧ G.Adj 2 4,
  False, G.Adj 1 7]

/-- Avoiding the seven sectors forces every retained edge to preserve
the displayed two-coloring. -/
theorem adj_preserves_side (G : SimpleGraph Face)
    (hsub : ∀ ⦃f g⦄, G.Adj f g → originalAdj f g)
    (hlocal : ¬ BadSector G) {f g : Face} (hfg : G.Adj f g) :
    side G f ↔ side G g := by
  have horiginal := hsub hfg
  have hgf : G.Adj g f := G.symm hfg
  unfold BadSector at hlocal
  fin_cases f <;> fin_cases g <;>
    simp [originalAdj, forwardAdj, side] at horiginal ⊢ <;> tauto

/-- Every retained walk preserves the same coloring. -/
theorem reachable_preserves_side (G : SimpleGraph Face)
    (hsub : ∀ ⦃f g⦄, G.Adj f g → originalAdj f g)
    (hlocal : ¬ BadSector G) {f g : Face} (hfg : G.Reachable f g) :
    side G f ↔ side G g := by
  have hp := (SimpleGraph.reachable_iff_reflTransGen (G := G) f g).mp hfg
  induction hp with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (adj_preserves_side G hsub hlocal hstep)

/-- The two original quadrilaterals cannot be connected while every
listed local sector is avoided. -/
theorem not_reachable_zero_one (G : SimpleGraph Face)
    (hsub : ∀ ⦃f g⦄, G.Adj f g → originalAdj f g)
    (hlocal : ¬ BadSector G) : ¬ G.Reachable 0 1 := by
  intro hp
  have hc := reachable_preserves_side G hsub hlocal hp
  simpa [side] using hc

/-- This applies to all retained graphs, with or without cycles. -/
theorem not_connected_of_no_badSector (G : SimpleGraph Face)
    (hsub : ∀ ⦃f g⦄, G.Adj f g → originalAdj f g)
    (hlocal : ¬ BadSector G) : ¬ G.Connected := by
  intro hc
  exact not_reachable_zero_one G hsub hlocal (hc.preconnected 0 1)

/-- A connected original-edge dual graph always contains a specified
local sector. Geometry must separately turn this conclusion into actual
interior overlap in an edge layout. -/
theorem connected_has_badSector (G : SimpleGraph Face)
    (hsub : ∀ ⦃f g⦄, G.Adj f g → originalAdj f g)
    (hc : G.Connected) : BadSector G := by
  by_contra hn
  exact not_connected_of_no_badSector G hsub hn hc

end Ununfoldability.Edge.ConvexFacedSevenVertex
