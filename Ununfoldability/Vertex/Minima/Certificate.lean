module

public import Mathlib.Data.List.Basic
public import Ununfoldability.Vertex.Minima.BoxLookup

@[expose] public section

/-!
# Exact support-certificate semantics

The checker in this module has no geometric axioms.  It proves an exhaustive
**finite disjunction**, not an unfolding theorem: a model assignment supplies
a support trail, satisfies one of two explicitly defined incidence tests, or
is one of the explicitly recorded residual assignments.  Turning either
incidence test into a geometric impossibility, and resolving the residuals,
are separate obligations.

The exporter supplies only data and witness indices.  All face models and
all model assignments are reconstructed here, and the kernel checks the
chosen witness for every assignment.  Neither JSON files nor Python verdicts
are consulted by Lean.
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

/-- Boolean reflection of `IsSupportTrail`, avoiding construction of a large
decidability proof for each finite row during kernel replay. -/
def checkTrail (g : Incidence) (table : List (List Model))
    (a : Assignment) (t : Trail) : Bool :=
  decide (t.length = g.faces.length) &&
  (List.range g.faces.length).all (fun f => decide ((t.map Step.face).count f = 1)) &&
  t.all (fun s => decide (s.face < g.faces.length) && decide (s.entry ≠ s.exit) &&
    decide (s.entry ∈ g.faces.getD s.face []) && decide (s.exit ∈ g.faces.getD s.face []) &&
    decide (orderedPair s.entry s.exit ∈ (selectedModel table a s.face).pairs)) &&
  consecutive t

theorem checkTrail_iff (g : Incidence) (table : List (List Model))
    (a : Assignment) (t : Trail) :
    checkTrail g table a t = true ↔ IsSupportTrail g table a t := by
  simp [checkTrail, IsSupportTrail, List.all_eq_true, and_assoc]

abbrev Box := List (List Nat)

def TrailShape (g : Incidence) (t : Trail) : Prop :=
  t.length = g.faces.length ∧
  (∀ f ∈ List.range g.faces.length, (t.map Step.face).count f = 1) ∧
  (∀ s ∈ t, s.face < g.faces.length ∧ s.entry ≠ s.exit ∧
    s.entry ∈ g.faces.getD s.face [] ∧ s.exit ∈ g.faces.getD s.face []) ∧
  consecutive t = true

def checkShape (g : Incidence) (t : Trail) : Bool :=
  decide (t.length = g.faces.length) &&
  (List.range g.faces.length).all (fun f => decide ((t.map Step.face).count f = 1)) &&
  t.all (fun s => decide (s.face < g.faces.length) && decide (s.entry ≠ s.exit) &&
    decide (s.entry ∈ g.faces.getD s.face []) && decide (s.exit ∈ g.faces.getD s.face [])) &&
  consecutive t

theorem checkShape_iff (g : Incidence) (t : Trail) :
    checkShape g t = true ↔ TrailShape g t := by
  simp [checkShape, TrailShape, List.all_eq_true, and_assoc]

/-- A box is a nonempty set of admissible model indices at each original face.
Every allowed index supports that face's pair in the supplied trail. -/
def BoxTrailValid (g : Incidence) (table : List (List Model))
    (t : Trail) (box : Box) : Prop :=
  TrailShape g t ∧ box.length = g.faces.length ∧
  (∀ f ∈ List.range g.faces.length, box.getD f [] ≠ []) ∧
  (∀ s ∈ t, ∀ j ∈ box.getD s.face [],
    j < (table.getD s.face []).length ∧
    orderedPair s.entry s.exit ∈ ((table.getD s.face []).getD j default).pairs)

def checkBoxTrail (g : Incidence) (table : List (List Model))
    (t : Trail) (box : Box) : Bool :=
  checkShape g t && decide (box.length = g.faces.length) &&
  (List.range g.faces.length).all (fun f => decide (box.getD f [] ≠ [])) &&
  t.all (fun s => (box.getD s.face []).all fun j =>
    decide (j < (table.getD s.face []).length) &&
    decide (orderedPair s.entry s.exit ∈ ((table.getD s.face []).getD j default).pairs))

theorem checkBoxTrail_iff (g : Incidence) (table : List (List Model))
    (t : Trail) (box : Box) :
    checkBoxTrail g table t box = true ↔ BoxTrailValid g table t box := by
  simp [checkBoxTrail, BoxTrailValid, checkShape_iff, List.all_eq_true, and_assoc]

def InBox (g : Incidence) (a : Assignment) (box : Box) : Prop :=
  ∀ f ∈ List.range g.faces.length, a.getD f 0 ∈ box.getD f []

def checkInBox (g : Incidence) (a : Assignment) (box : Box) : Bool :=
  (List.range g.faces.length).all fun f => decide (a.getD f 0 ∈ box.getD f [])

theorem checkInBox_iff (g : Incidence) (a : Assignment) (box : Box) :
    checkInBox g a box = true ↔ InBox g a box := by
  simp [checkInBox, InBox, List.all_eq_true]

theorem supportTrail_of_box (g : Incidence) (table : List (List Model))
    (a : Assignment) (t : Trail) (box : Box)
    (hv : BoxTrailValid g table t box) (ha : InBox g a box) :
    IsSupportTrail g table a t := by
  rcases hv with ⟨⟨hlen, hfaces, hsteps, hcon⟩, _, _, hpairs⟩
  refine ⟨hlen, hfaces, ?_, hcon⟩
  intro s hs
  rcases hsteps s hs with ⟨hbound, hne, hin, hout⟩
  have hm := ha s.face (List.mem_range.mpr hbound)
  have hp := (hpairs s hs (a.getD s.face 0) hm).2
  exact ⟨hbound, hne, hin, hout, hp⟩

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

/-- Codes 0 and 1 designate explicit exclusion tests; 2 designates an
explicit residual; code `j+3` designates the `j`th supplied trail. -/
def OutcomeValid (g : Incidence) (table : List (List Model))
    (trails : Array Trail) (residuals : List Assignment)
    (a : Assignment) : Nat → Prop
  | 0 => HullExcluded g table a
  | 1 => CubicCornerExcluded g table a
  | 2 => a ∈ residuals
  | j + 3 => j < trails.size ∧ IsSupportTrail g table a (trails.getD j [])

instance (g : Incidence) (table : List (List Model)) (trails : Array Trail)
    (residuals : List Assignment) (a : Assignment) (code : Nat) :
    Decidable (OutcomeValid g table trails residuals a code) := by
  unfold OutcomeValid
  split <;> infer_instance

def checkWitnessLists (g : Incidence) (table : List (List Model)) :
    List Trail → List Box → Bool
  | [], [] => true
  | t :: ts, box :: boxes => checkBoxTrail g table t box && checkWitnessLists g table ts boxes
  | _, _ => false

theorem checkWitnessLists_sound (g : Incidence) (table : List (List Model))
    (trails : List Trail) (boxes : List Box)
    (h : checkWitnessLists g table trails boxes = true)
    (j : Nat) (hj : j < trails.length) :
    BoxTrailValid g table (trails.getD j []) (boxes.getD j []) := by
  induction trails generalizing boxes j with
  | nil => simp at hj
  | cons t ts ih =>
    cases boxes with
    | nil => simp [checkWitnessLists] at h
    | cons box boxes =>
      have hh := Bool.and_eq_true_iff.mp h
      cases j with
      | zero => exact (checkBoxTrail_iff g table t box).mp hh.1
      | succ j =>
        exact ih boxes hh.2 j (by simpa using hj)

def checkWitnesses (g : Incidence) (table : List (List Model))
    (trails : Array Trail) (boxes : Array Box) : Bool :=
  checkWitnessLists g table trails.toList boxes.toList

theorem checkWitnesses_sound (g : Incidence) (table : List (List Model))
    (trails : Array Trail) (boxes : Array Box)
    (h : checkWitnesses g table trails boxes = true) (j : Nat) (hj : j < trails.size) :
    BoxTrailValid g table (trails.getD j []) (boxes.getD j []) := by
  simpa [Array.getD_eq_getD_getElem?] using
    checkWitnessLists_sound g table trails.toList boxes.toList h j hj

def checkOutcome (g : Incidence) (table : List (List Model))
    (trails : Array Trail) (boxes : Array Box) (residuals : List Assignment)
    (a : Assignment) : Nat → Bool
  | 0 => decide (HullExcluded g table a)
  | 1 => decide (CubicCornerExcluded g table a)
  | 2 => decide (a ∈ residuals)
  | j + 3 => decide (j < trails.size) && checkInBox g a (boxes.getD j [])

theorem checkOutcome_sound (g : Incidence) (table : List (List Model))
    (trails : Array Trail) (boxes : Array Box) (residuals : List Assignment)
    (hw : checkWitnesses g table trails boxes = true)
    (a : Assignment) (code : Nat)
    (h : checkOutcome g table trails boxes residuals a code = true) :
    OutcomeValid g table trails residuals a code := by
  cases code with
  | zero => exact of_decide_eq_true h
  | succ code =>
    cases code with
    | zero => exact of_decide_eq_true h
    | succ code =>
      cases code with
      | zero => exact of_decide_eq_true h
      | succ j =>
        have hh := Bool.and_eq_true_iff.mp h
        have hj : j < trails.size := of_decide_eq_true hh.1
        exact ⟨hj, supportTrail_of_box g table a (trails.getD j []) (boxes.getD j [])
          (checkWitnesses_sound g table trails boxes hw j hj)
          ((checkInBox_iff g a (boxes.getD j [])).mp hh.2)⟩

/-- Check matching rows; missing or extra outcome rows are rejected. -/
def checkRows (g : Incidence) (table : List (List Model))
    (trails : Array Trail) (boxes : Array Box) (residuals : List Assignment) :
    List Assignment → List Nat → Bool
  | [], [] => true
  | a :: rest, code :: codes =>
      checkOutcome g table trails boxes residuals a code &&
        checkRows g table trails boxes residuals rest codes
  | _, _ => false

theorem checkRows_sound (g : Incidence) (table : List (List Model))
    (trails : Array Trail) (boxes : Array Box) (residuals : List Assignment)
    (hw : checkWitnesses g table trails boxes = true)
    (as : List Assignment) (codes : List Nat)
    (h : checkRows g table trails boxes residuals as codes = true) :
    ∀ a ∈ as, ∃ code ∈ codes, OutcomeValid g table trails residuals a code := by
  induction as generalizing codes with
  | nil => simp
  | cons a rest ih =>
    cases codes with
    | nil => simp [checkRows] at h
    | cons code codes =>
      have hh := Bool.and_eq_true_iff.mp h
      have hv : OutcomeValid g table trails residuals a code :=
        checkOutcome_sound g table trails boxes residuals hw a code hh.1
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨code, List.mem_cons_self, hv⟩
      · obtain ⟨k, hk, hvalid⟩ := ih codes hh.2 b hb
        exact ⟨k, List.mem_cons_of_mem code hk, hvalid⟩

/-- An exhaustive binary case split. The left child fixes one model index;
the right child removes it from that face's current domain. -/
inductive Decision where
  | empty
  | trail (index : Nat)
  | hull
  | corner
  | residual
  | branch (face model : Nat) (yes no : Decision)
  | split (face : Nat) (models : List Nat) (yes no : Decision)
  deriving DecidableEq, Inhabited, Repr

structure Entry where
  incidence : Incidence
  trails : Array Trail
  boxes : Array Box
  boxLookup : LookupTree Box := .empty
  residuals : List Assignment
  outcomes : List Nat
  tree : Decision := .empty
  deriving DecidableEq, Inhabited

def checkEntry (e : Entry) : Bool :=
  checkWitnesses e.incidence (modelTable e.incidence) e.trails e.boxes &&
    checkRows e.incidence (modelTable e.incidence) e.trails e.boxes e.residuals
      (assignments e.incidence) e.outcomes

def HasSupportTrail (g : Incidence) (a : Assignment) : Prop :=
  ∃ t, IsSupportTrail g (modelTable g) a t

/-- The semantic conclusion of replay. The last three disjuncts are printed
obligations, not assertions that a geometric realization is impossible. -/
def Covered (g : Incidence) (residuals : List Assignment) (a : Assignment) : Prop :=
  HasSupportTrail g a ∨ HullExcluded g (modelTable g) a ∨
    CubicCornerExcluded g (modelTable g) a ∨ a ∈ residuals

theorem checkEntry_sound (e : Entry) (h : checkEntry e = true)
    (a : Assignment) (ha : a ∈ assignments e.incidence) :
    Covered e.incidence e.residuals a := by
  obtain ⟨code, _, hc⟩ := checkRows_sound e.incidence (modelTable e.incidence)
    e.trails e.boxes e.residuals (Bool.and_eq_true_iff.mp h).1
    (assignments e.incidence) e.outcomes (Bool.and_eq_true_iff.mp h).2 a ha
  cases code with
  | zero => exact Or.inr (Or.inl hc)
  | succ code =>
    cases code with
    | zero => exact Or.inr (Or.inr (Or.inl hc))
    | succ code =>
      cases code with
      | zero => exact Or.inr (Or.inr (Or.inr hc))
      | succ j => exact Or.inl ⟨e.trails.getD j [], hc.2⟩

end Ununfoldability.Vertex.Minima
