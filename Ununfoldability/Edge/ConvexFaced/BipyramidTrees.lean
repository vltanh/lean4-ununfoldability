module

public import Mathlib

@[expose] public section

/-!
# The 27 two-fan cuts of a triangular bipyramid

Vertex labels are `0=A`, `1=B`, `2=C`, `3=X`, `4=Y`. Face labels
are `0=XAB`, `1=XBC`, `2=XCA`, `3=YAB`, `4=YBC`, `5=YCA`.
A choice keeps one equatorial edge and cuts one spoke at each apex.

The finite checks below certify the exact original-edge incidences, the
27 distinct cut sets, their primal and dual parent trees, and connectivity
through those actual edges. They also count all 75 rooted primal trees.
They do not assert nonoverlap or construct a geometric `EdgeLayout`.

This is an uncompiled Lean source draft. Every finite proof uses `decide`;
there is no `native_decide`, external oracle, or certificate assumption.
-/

namespace Ununfoldability.Edge.BipyramidTrees

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev Vertex := Fin 5
abbrev Face := Fin 6
abbrev Edge := Fin 9
abbrev Choice := Fin 3 × Fin 3 × Fin 3

/-- Original edges: `AB, BC, CA, XA, XB, XC, YA, YB, YC`. -/
def primalEdge : Edge → Vertex × Vertex :=
  ![(0, 1), (1, 2), (2, 0), (3, 0), (3, 1), (3, 2),
    (4, 0), (4, 1), (4, 2)]

/-- The two original faces incident with each edge, in the same edge order. -/
def dualEdge : Edge → Face × Face :=
  ![(0, 3), (1, 4), (2, 5), (0, 2), (0, 1), (1, 2),
    (3, 5), (3, 4), (4, 5)]

/-- Compatible oriented original triangular face boundaries. -/
def faceBoundary : Face → List Vertex :=
  ![[3, 0, 1], [3, 1, 2], [3, 2, 0],
    [4, 1, 0], [4, 2, 1], [4, 0, 2]]

/-- Every listed hinge is precisely an original common edge of its two faces. -/
theorem edge_face_incidence : ∀ e : Edge, ∀ f : Face,
    ((primalEdge e).1 ∈ faceBoundary f ∧
      (primalEdge e).2 ∈ faceBoundary f) ↔
    f = (dualEdge e).1 ∨ f = (dualEdge e).2 := by
  decide

/-- No loops or duplicate undirected edges occur in either graph. -/
theorem incidence_simple :
    (∀ e : Edge, (primalEdge e).1 ≠ (primalEdge e).2) ∧
    (∀ e : Edge, (dualEdge e).1 ≠ (dualEdge e).2) ∧
    (∀ e e' : Edge,
      (primalEdge e = primalEdge e' ∨
        primalEdge e = ((primalEdge e').2, (primalEdge e').1)) → e = e') ∧
    (∀ e e' : Edge,
      (dualEdge e = dualEdge e' ∨
        dualEdge e = ((dualEdge e').2, (dualEdge e').1)) → e = e') := by
  decide

/-- `c.1` is the retained equator; `c.2.1,c.2.2` name the cut X,Y spokes. -/
def cutEdges (c : Choice) : Finset Edge :=
  Finset.univ.filter fun e =>
    (e.val < 3 ∧ e.val ≠ c.1.val) ∨
      e.val = 3 + c.2.1.val ∨ e.val = 6 + c.2.2.val

/-- Every original edge outside the cut tree remains a whole-edge hinge. -/
def keptEdges (c : Choice) : Finset Edge := Finset.univ \ cutEdges c

theorem cut_kept_partition : ∀ c : Choice,
    Disjoint (cutEdges c) (keptEdges c) ∧
    cutEdges c ∪ keptEdges c = Finset.univ ∧
    (cutEdges c).card = 4 ∧ (keptEdges c).card = 5 := by
  decide

theorem choice_injective : Function.Injective cutEdges := by
  decide

/-- Exactly 27 distinct primal cut sets occur in the two-fan construction. -/
theorem candidate_count :
    (Finset.univ.image cutEdges).card = 27 := by
  decide

/-- Undirected adjacency through a selected, original edge. -/
def adjacent {n : ℕ} (endpoints : Edge → Fin n × Fin n)
    (selected : Finset Edge) (u v : Fin n) : Prop :=
  ∃ e ∈ selected, endpoints e = (u, v) ∨ endpoints e = (v, u)

instance {n : ℕ} (endpoints : Edge → Fin n × Fin n)
    (selected : Finset Edge) (u v : Fin n) :
    Decidable (adjacent endpoints selected u v) :=
  inferInstanceAs (Decidable
    (∃ e ∈ selected, endpoints e = (u, v) ∨ endpoints e = (v, u)))

/-- Explicit parent iteration, with the start vertex at step zero. -/
def ancestor {α : Type*} (parent : α → α) : ℕ → α → α
  | 0, v => v
  | k + 1, v => ancestor parent k (parent v)

/-- A finite rooted-tree check: adjacency to every nonroot parent, termination
at the root, and exactly one fewer selected edges than vertices. With
`incidence_simple`, these are the ordinary connected-tree conditions. -/
def ParentTreeValid {n : ℕ} (endpoints : Edge → Fin n × Fin n)
    (selected : Finset Edge) (root : Fin n) (parent : Fin n → Fin n) : Prop :=
  parent root = root ∧
  (∀ v : Fin n, v ≠ root → adjacent endpoints selected v (parent v)) ∧
  (∀ v : Fin n, ancestor parent (n - 1) v = root) ∧
  selected.card + 1 = n

instance {n : ℕ} (endpoints : Edge → Fin n × Fin n)
    (selected : Finset Edge) (root : Fin n) (parent : Fin n → Fin n) :
    Decidable (ParentTreeValid endpoints selected root parent) :=
  inferInstanceAs (Decidable
    (parent root = root ∧
    (∀ v : Fin n, v ≠ root → adjacent endpoints selected v (parent v)) ∧
    (∀ v : Fin n, ancestor parent (n - 1) v = root) ∧
    selected.card + 1 = n))

private def choiceIndex (c : Choice) : Fin 27 :=
  ⟨9 * c.1.val + 3 * c.2.1.val + c.2.2.val, by
    have h₀ := c.1.isLt
    have h₁ := c.2.1.isLt
    have h₂ := c.2.2.isLt
    omega⟩

/-- Parents of vertices `1,2,3,4`, rooted at vertex `0`. The row order is
lexicographic in `(retained equator, cut X spoke, cut Y spoke)`. -/
private def primalParentTable : Fin 27 → (Fin 4 → Vertex) :=
  ![![2, 0, 0, 0],
    ![2, 0, 0, 1],
    ![2, 0, 0, 2],
    ![2, 0, 1, 0],
    ![2, 0, 1, 1],
    ![2, 0, 1, 2],
    ![2, 0, 2, 0],
    ![2, 0, 2, 1],
    ![2, 0, 2, 2],
    ![0, 0, 0, 0],
    ![0, 0, 0, 1],
    ![0, 0, 0, 2],
    ![0, 0, 1, 0],
    ![0, 0, 1, 1],
    ![0, 0, 1, 2],
    ![0, 0, 2, 0],
    ![0, 0, 2, 1],
    ![0, 0, 2, 2],
    ![0, 1, 0, 0],
    ![0, 1, 0, 1],
    ![0, 1, 0, 2],
    ![0, 1, 1, 0],
    ![0, 1, 1, 1],
    ![0, 1, 1, 2],
    ![0, 1, 2, 0],
    ![0, 1, 2, 1],
    ![0, 1, 2, 2]]

/-- Parents of faces `1,2,3,4,5`, rooted at face `0`, in the same row order. -/
private def dualParentTable : Fin 27 → (Fin 5 → Face) :=
  ![![0, 1, 0, 3, 4],
    ![0, 1, 0, 5, 3],
    ![0, 1, 0, 3, 3],
    ![2, 0, 0, 3, 4],
    ![2, 0, 0, 5, 3],
    ![2, 0, 0, 3, 3],
    ![0, 0, 0, 3, 4],
    ![0, 0, 0, 5, 3],
    ![0, 0, 0, 3, 3],
    ![0, 1, 4, 1, 4],
    ![0, 1, 5, 1, 4],
    ![0, 1, 4, 1, 3],
    ![2, 0, 4, 1, 4],
    ![2, 0, 5, 1, 4],
    ![2, 0, 4, 1, 3],
    ![0, 0, 4, 1, 4],
    ![0, 0, 5, 1, 4],
    ![0, 0, 4, 1, 3],
    ![0, 1, 4, 5, 2],
    ![0, 1, 5, 5, 2],
    ![0, 1, 5, 3, 2],
    ![2, 0, 4, 5, 2],
    ![2, 0, 5, 5, 2],
    ![2, 0, 5, 3, 2],
    ![0, 0, 4, 5, 2],
    ![0, 0, 5, 5, 2],
    ![0, 0, 5, 3, 2]]

/-- A root-absorbing function from its four nonroot parent entries. -/
def rootPrimalParent (p : Fin 4 → Vertex) (v : Vertex) : Vertex :=
  match v.val with
  | 0 => 0
  | 1 => p 0
  | 2 => p 1
  | 3 => p 2
  | _ => p 3

/-- A root-absorbing function from its five nonroot parent entries. -/
def rootDualParent (p : Fin 5 → Face) (f : Face) : Face :=
  match f.val with
  | 0 => 0
  | 1 => p 0
  | 2 => p 1
  | 3 => p 2
  | 4 => p 3
  | _ => p 4

def primalParent (c : Choice) : Vertex → Vertex :=
  rootPrimalParent (primalParentTable (choiceIndex c))

def dualParent (c : Choice) : Face → Face :=
  rootDualParent (dualParentTable (choiceIndex c))

/-- Every candidate's four cuts form a rooted tree on all five vertices. -/
theorem primal_parent_valid : ∀ c : Choice,
    ParentTreeValid primalEdge (cutEdges c) 0 (primalParent c) := by
  decide

/-- Every complementary set of five retained hinges connects all six faces
as a rooted tree through their actual common original edges. -/
theorem dual_parent_valid : ∀ c : Choice,
    ParentTreeValid dualEdge (keptEdges c) 0 (dualParent c) := by
  decide

private theorem adjacent_symm {n : ℕ} {endpoints : Edge → Fin n × Fin n}
    {selected : Finset Edge} {u v : Fin n}
    (h : adjacent endpoints selected u v) : adjacent endpoints selected v u := by
  obtain ⟨e, he, h⟩ := h
  rcases h with h | h
  · exact ⟨e, he, Or.inr h⟩
  · exact ⟨e, he, Or.inl h⟩

private theorem parent_path {α : Type*} (R : α → α → Prop)
    (parent : α → α) (root : α)
    (hedge : ∀ v, v ≠ root → R v (parent v)) :
    ∀ k v, ancestor parent k v = root → Relation.ReflTransGen R v root := by
  intro k
  induction k with
  | zero =>
      intro v hv
      change v = root at hv
      subst v
      exact .refl
  | succ k ih =>
      intro v hv
      by_cases hroot : v = root
      · subst v
        exact .refl
      · change ancestor parent k (parent v) = root at hv
        exact (Relation.ReflTransGen.single (hedge v hroot)).trans
          (ih (parent v) hv)

private theorem path_symm {n : ℕ} {endpoints : Edge → Fin n × Fin n}
    {selected : Finset Edge} {u v : Fin n}
    (h : Relation.ReflTransGen (adjacent endpoints selected) u v) :
    Relation.ReflTransGen (adjacent endpoints selected) v u := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
      exact (Relation.ReflTransGen.single (adjacent_symm hstep)).trans ih

/-- The finite parent check implies ordinary path connectivity. This proof
uses the parent chains, rather than treating connectivity as a table label. -/
theorem connected_of_parent_valid {n : ℕ} {endpoints : Edge → Fin n × Fin n}
    {selected : Finset Edge} {root : Fin n} {parent : Fin n → Fin n}
    (h : ParentTreeValid endpoints selected root parent) (u v : Fin n) :
    Relation.ReflTransGen (adjacent endpoints selected) u v := by
  have hu := parent_path (adjacent endpoints selected) parent root h.2.1
    (n - 1) u (h.2.2.1 u)
  have hv := parent_path (adjacent endpoints selected) parent root h.2.1
    (n - 1) v (h.2.2.1 v)
  exact hu.trans (path_symm hv)

theorem cut_graph_connected (c : Choice) (u v : Vertex) :
    Relation.ReflTransGen (adjacent primalEdge (cutEdges c)) u v :=
  connected_of_parent_valid (primal_parent_valid c) u v

theorem hinge_graph_connected (c : Choice) (f g : Face) :
    Relation.ReflTransGen (adjacent dualEdge (keptEdges c)) f g :=
  connected_of_parent_valid (dual_parent_valid c) f g

/-- Full-graph rooted parent encodings, independently of the 27 candidates. -/
def FullPrimalTreeValid (p : Fin 4 → Vertex) : Prop :=
  (∀ v : Vertex, v ≠ 0 →
    adjacent primalEdge Finset.univ v (rootPrimalParent p v)) ∧
  ∀ v : Vertex, ancestor (rootPrimalParent p) 4 v = 0

instance (p : Fin 4 → Vertex) : Decidable (FullPrimalTreeValid p) :=
  inferInstanceAs (Decidable
    ((∀ v : Vertex, v ≠ 0 →
      adjacent primalEdge Finset.univ v (rootPrimalParent p v)) ∧
    ∀ v : Vertex, ancestor (rootPrimalParent p) 4 v = 0))

def allPrimalTrees : Finset (Fin 4 → Vertex) :=
  Finset.univ.filter FullPrimalTreeValid

/-- There are 75 rooted spanning-tree parent encodings for the full
triangular-bipyramid graph. Rooting at `A` makes the encoding unique. -/
theorem allPrimalTrees_card : allPrimalTrees.card = 75 := by
  decide

end Ununfoldability.Edge.BipyramidTrees
