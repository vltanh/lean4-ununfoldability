module

public import Mathlib.Data.List.Basic

@[expose] public section

/-!
# Exact support-certificate semantics

These definitions have no geometric axioms. They state the finite disjunction
that the catalogue certificates establish, not an unfolding theorem: a model
assignment supplies a support trail, satisfies one of two explicitly defined
incidence tests, or is one of the explicitly recorded residual assignments.
Turning either incidence test into a geometric impossibility, and resolving
the residuals, are separate obligations.
-/

namespace Ununfoldability.Vertex.Minima

abbrev Pair := Nat × Nat
abbrev Assignment := List Nat

def orderedPair (a b : Nat) : Pair := (min a b, max a b)

/-- Lexicographic subsequences; the order agrees with the printed tables. -/
def choose {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | n + 1, a :: as => (choose n as).map (a :: ·) ++ choose (n + 1) as

structure Model where
  pairs : List Pair
  omitted : List Nat
  hull : List Nat
  deriving DecidableEq, Inhabited, Repr

structure Incidence where
  vertices : Nat
  faces : List (List Nat)
  edges : List Pair
  deriving DecidableEq, Inhabited, Repr

def allPairs (vs : List Nat) : List Pair :=
  (choose 2 vs).map fun p => orderedPair (p.getD 0 0) (p.getD 1 0)

def triangularModel (cycle hull : List Nat) : Model :=
  ⟨allPairs hull, cycle.filter (fun v => !hull.contains v), hull⟩

def fourPortModel (hull : List Nat) : Model :=
  ⟨[orderedPair (hull.getD 0 0) (hull.getD 2 0),
    orderedPair (hull.getD 1 0) (hull.getD 3 0)], [], hull⟩

/-- The exact conservative models used in the research certificate. -/
def modelsFor (cycle : List Nat) : List Model :=
  if cycle.length = 3 then [triangularModel cycle cycle]
  else (choose 3 cycle).map (triangularModel cycle) ++
    (choose 4 cycle).map fourPortModel

def modelTable (g : Incidence) : List (List Model) := g.faces.map modelsFor

/-- Cartesian product, including the unique empty assignment. -/
def assignmentsFor : List (List Model) → List Assignment
  | [] => [[]]
  | ms :: rest => (List.range ms.length).flatMap fun j =>
      (assignmentsFor rest).map (j :: ·)

def assignments (g : Incidence) : List Assignment := assignmentsFor (modelTable g)

/-- One in-range model index for each face, with no omitted or extra faces. -/
def AdmissibleAssignment : List (List Model) → Assignment → Prop
  | [], [] => True
  | ms :: rest, j :: js => j < ms.length ∧ AdmissibleAssignment rest js
  | _, _ => False

instance admissibleAssignmentDecidable :
    (table : List (List Model)) → (a : Assignment) → Decidable (AdmissibleAssignment table a)
  | [], [] => isTrue trivial
  | [], _ :: _ => isFalse id
  | _ :: _, [] => isFalse id
  | ms :: rest, j :: js =>
      letI := admissibleAssignmentDecidable rest js
      inferInstanceAs (Decidable (j < ms.length ∧ AdmissibleAssignment rest js))

theorem mem_assignmentsFor (table : List (List Model)) (a : Assignment) :
    a ∈ assignmentsFor table ↔ AdmissibleAssignment table a := by
  induction table generalizing a with
  | nil => cases a <;> simp [assignmentsFor, AdmissibleAssignment]
  | cons ms rest ih =>
    cases a <;> simp [assignmentsFor, AdmissibleAssignment, ih]

theorem mem_assignments (g : Incidence) (a : Assignment) :
    a ∈ assignments g ↔ AdmissibleAssignment (modelTable g) a :=
  mem_assignmentsFor (modelTable g) a

def selectedModel (table : List (List Model)) (a : Assignment) (f : Nat) : Model :=
  (table.getD f []).getD (a.getD f 0) default

structure Step where
  face : Nat
  entry : Nat
  exit : Nat
  deriving DecidableEq, Inhabited, Repr

abbrev Trail := List Step

def consecutive : Trail → Bool
  | [] => true
  | [_] => true
  | s :: t :: rest => (s.exit == t.entry) && consecutive (t :: rest)

/-- A spanning trail uses every original face once, in a consecutive order,
and its entry/exit pair belongs to that face's selected support model. -/
def IsSupportTrail (g : Incidence) (table : List (List Model))
    (a : Assignment) (t : Trail) : Prop :=
  t.length = g.faces.length ∧
  (∀ f ∈ List.range g.faces.length, (t.map Step.face).count f = 1) ∧
  (∀ s ∈ t, s.face < g.faces.length ∧ s.entry ≠ s.exit ∧
    s.entry ∈ g.faces.getD s.face [] ∧ s.exit ∈ g.faces.getD s.face [] ∧
    orderedPair s.entry s.exit ∈ (selectedModel table a s.face).pairs) ∧
  consecutive t = true

instance (g : Incidence) (table : List (List Model)) (a : Assignment) (t : Trail) :
    Decidable (IsSupportTrail g table a t) := by
  unfold IsSupportTrail
  infer_instance

def omittedVertices (g : Incidence) (table : List (List Model))
    (a : Assignment) : List Nat :=
  ((List.range g.faces.length).flatMap fun f =>
    (selectedModel table a f).omitted).eraseDups

/-- Purely combinatorial test. Its geometric soundness is not assumed here. -/
def HullExcluded (g : Incidence) (table : List (List Model)) (a : Assignment) : Prop :=
  g.vertices < (omittedVertices g table a).length + 4

instance (g : Incidence) (table : List (List Model)) (a : Assignment) :
    Decidable (HullExcluded g table a) := inferInstanceAs (Decidable (_ < _))

def degree (g : Incidence) (v : Nat) : Nat :=
  (g.edges.filter fun p => p.1 == v || p.2 == v).length

def forcedCorner (cycle : List Nat) (m : Model) (v : Nat) : Bool :=
  (List.range cycle.length).any fun i =>
    cycle.getD i 0 == v && m.omitted.contains v &&
    m.hull.contains (cycle.getD ((i + cycle.length - 1) % cycle.length) 0) &&
    m.hull.contains (cycle.getD ((i + 1) % cycle.length) 0)

def cornerCount (g : Incidence) (table : List (List Model))
    (a : Assignment) (v : Nat) : Nat :=
  ((List.range g.faces.length).filter fun f =>
    forcedCorner (g.faces.getD f []) (selectedModel table a f) v).length

/-- Purely combinatorial test. Its geometric soundness is a separate lemma. -/
def CubicCornerExcluded (g : Incidence) (table : List (List Model))
    (a : Assignment) : Prop :=
  ∃ v : Fin g.vertices, degree g v = 3 ∧ 1 < cornerCount g table a v

instance (g : Incidence) (table : List (List Model)) (a : Assignment) :
    Decidable (CubicCornerExcluded g table a) := by
  unfold CubicCornerExcluded
  infer_instance

end Ununfoldability.Vertex.Minima
