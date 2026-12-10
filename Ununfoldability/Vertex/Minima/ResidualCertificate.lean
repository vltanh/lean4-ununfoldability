module

public import Ununfoldability.Vertex.Minima.Certificate

@[expose] public section

/-!
# Finite weak-hull refinement

This module records exactly what the residual replay proves.  In particular,
`HasAlternativeTrails` checks **every** member of a supplied weak-pair
disjunction, but does not assert that any member is geometrically supported.
The latter is a separate geometric theorem. Likewise the shared-corner and
notch tests below check incidence hypotheses, not their impossibility.
-/

namespace Ununfoldability.Vertex.Minima

def cyclicCompatible (e f : Pair) : Bool :=
  e.1 == f.1 || e.1 == f.2 || e.2 == f.1 || e.2 == f.2 ||
  (e.1 < f.1 && f.1 < e.2 && e.2 < f.2) ||
  (f.1 < e.1 && e.1 < f.2 && f.2 < e.2)

def cyclicSupportGraphs (n : Nat) : List (List Pair) :=
  (choose n (allPairs (List.range n))).filter fun es =>
    (List.range n).all (fun v => es.any fun e => e.1 == v || e.2 == v) &&
    es.all (fun e => es.all (cyclicCompatible e))

def onHull (hull : List Nat) (es : List Pair) : List Pair :=
  es.map fun e => orderedPair (hull.getD e.1 0) (hull.getD e.2 0)

/-- Enumerate actual hulls and the cyclic support graphs used by the weak
refinement. This is a finite definition, independent of the exported data. -/
def refinementsFor (cycle : List Nat) (m : Model) : List Model :=
  if m.hull.length = 4 ∧ m.omitted = [] then
    ((List.range (cycle.length + 1)).drop 4).flatMap fun n =>
      ((choose n cycle).filter fun hull =>
        m.hull.all (hull.contains ·)).flatMap fun hull =>
        ((cyclicSupportGraphs n).map (onHull hull)).filterMap fun pairs =>
          if m.pairs.all (pairs.contains ·) then
            some ⟨pairs, cycle.filter (fun v => !hull.contains v), hull⟩
          else none
  else [m]

def refinementTable (g : Incidence) (original : Assignment) : List (List Model) :=
  (List.range g.faces.length).map fun f =>
    refinementsFor (g.faces.getD f []) (selectedModel (modelTable g) original f)

def sameMembers (as bs : List Nat) : Bool :=
  as.all (bs.contains ·) && bs.all (as.contains ·)

def boundaryEdge (cycle : List Nat) (u v : Nat) : Bool :=
  (List.range cycle.length).any fun i =>
    let a := cycle.getD i 0
    let b := cycle.getD ((i + 1) % cycle.length) 0
    (a == u && b == v) || (a == v && b == u)

/-- A specified non-hull corner in two faces meeting in a full edge. -/
def SharedCornerInput (g : Incidence) (table : List (List Model))
    (a : Assignment) : Prop :=
  ∃ v : Fin g.vertices, ∃ f h : Fin g.faces.length,
    f.val < h.val ∧
    forcedCorner (g.faces.getD f []) (selectedModel table a f) v = true ∧
    forcedCorner (g.faces.getD h []) (selectedModel table a h) v = true ∧
    ((g.faces.getD f []).filter (fun w => (g.faces.getD h []).contains w)).length = 2 ∧
    ∃ w : Fin g.vertices, w ≠ v ∧
      orderedPair v w ∈ g.edges ∧
      boundaryEdge (g.faces.getD f []) v w = true ∧
      boundaryEdge (g.faces.getD h []) v w = true

instance (g : Incidence) (table : List (List Model)) (a : Assignment) :
    Decidable (SharedCornerInput g table a) := by
  unfold SharedCornerInput
  infer_instance

structure Notch where
  faces : List Nat
  inner : List Nat
  outer : List Nat
  deriving DecidableEq, Inhabited, Repr

def notchFaceInput (g : Incidence) (table : List (List Model))
    (a : Assignment) (n : Notch) (f : Nat) : Bool :=
  let cycle := g.faces.getD f []
  let m := selectedModel table a f
  cycle.length == 5 && m.hull.length == 3 && m.omitted.length == 2 &&
    m.omitted.all (n.inner.contains ·) &&
    (List.range cycle.length).any (fun i =>
      m.omitted.contains (cycle.getD i 0) &&
      m.omitted.contains (cycle.getD ((i + 1) % cycle.length) 0) &&
      n.outer.contains (cycle.getD ((i + cycle.length - 1) % cycle.length) 0) &&
      n.outer.contains (cycle.getD ((i + 2) % cycle.length) 0))

/-- The complete finite hypotheses of the three-pentagon notch configuration.
No geometric exclusion is built into this predicate. -/
def NotchInput (g : Incidence) (table : List (List Model))
    (a : Assignment) (n : Notch) : Prop :=
  n.faces.length = 3 ∧ n.faces.Nodup ∧
  n.inner.length = 3 ∧ n.inner.Nodup ∧
  n.outer.length = 3 ∧ n.outer.Nodup ∧
  (∀ v ∈ n.inner ++ n.outer, v < g.vertices) ∧
  (∀ v ∈ n.inner, v ∉ n.outer) ∧
  (∀ f ∈ n.faces, f < g.faces.length) ∧
  g.faces.any (sameMembers n.inner) = true ∧
  (∀ v ∈ n.inner, degree g v = 3) ∧
  sameMembers (n.faces.flatMap (fun f => g.faces.getD f [])) (List.range g.vertices) = true ∧
  (∀ f ∈ n.faces, notchFaceInput g table a n f = true) ∧
  (∀ v ∈ n.inner,
    (n.faces.filter fun f => (selectedModel table a f).omitted.contains v).length = 2)

instance (g : Incidence) (table : List (List Model)) (a : Assignment) (n : Notch) :
    Decidable (NotchInput g table a n) := by
  unfold NotchInput
  infer_instance

structure Alternative where
  extra : Step
  trail : Trail
  deriving DecidableEq, Inhabited, Repr

def augmentTable (table : List (List Model)) (a : Assignment)
    (extra : Step) : List (List Model) :=
  (List.range table.length).map fun f =>
    let m := selectedModel table a f
    [if f = extra.face then
      { m with pairs := orderedPair extra.entry extra.exit :: m.pairs }
     else m]

def AlternativeValid (g : Incidence) (table : List (List Model))
    (a : Assignment) (w : Alternative) : Prop :=
  w.extra.face < g.faces.length ∧ w.extra.entry ≠ w.extra.exit ∧
  w.extra.entry ∈ g.faces.getD w.extra.face [] ∧
  w.extra.exit ∈ g.faces.getD w.extra.face [] ∧
  IsSupportTrail g (augmentTable table a w.extra)
    (List.replicate table.length 0) w.trail

instance (g : Incidence) (table : List (List Model)) (a : Assignment) (w : Alternative) :
    Decidable (AlternativeValid g table a w) := by
  unfold AlternativeValid
  infer_instance

/-- Every possible extra-pair alternative supplies a trail. The actual
geometric disjunction is intentionally not asserted by this predicate. -/
def HasAlternativeTrails (g : Incidence) (table : List (List Model))
    (a : Assignment) (ws : List Alternative) : Prop :=
  ws ≠ [] ∧ ∀ w ∈ ws, AlternativeValid g table a w

instance (g : Incidence) (table : List (List Model)) (a : Assignment)
    (ws : List Alternative) : Decidable (HasAlternativeTrails g table a ws) := by
  unfold HasAlternativeTrails
  infer_instance

structure ResidualEntry where
  incidence : Incidence
  original : Assignment
  trails : List Trail
  notch : Notch
  alternatives : List Alternative
  outcomes : List Nat
  deriving Inhabited

/-- Codes 0,1,2,3 name hull, shared-corner, notch, and additional-pair
obligations; codes `j+4` give direct support trails. -/
def ResidualOutcomeValid (e : ResidualEntry) (table : List (List Model))
    (a : Assignment) : Nat → Prop
  | 0 => HullExcluded e.incidence table a
  | 1 => SharedCornerInput e.incidence table a
  | 2 => NotchInput e.incidence table a e.notch
  | 3 => HasAlternativeTrails e.incidence table a e.alternatives
  | j + 4 => j < e.trails.length ∧ IsSupportTrail e.incidence table a (e.trails.getD j [])

instance (e : ResidualEntry) (table : List (List Model)) (a : Assignment) (code : Nat) :
    Decidable (ResidualOutcomeValid e table a code) := by
  unfold ResidualOutcomeValid
  split <;> infer_instance

def checkResidualRows (e : ResidualEntry) (table : List (List Model)) :
    List Assignment → List Nat → Bool
  | [], [] => true
  | a :: rest, code :: codes =>
      decide (ResidualOutcomeValid e table a code) &&
        checkResidualRows e table rest codes
  | _, _ => false

def checkResidualEntry (e : ResidualEntry) : Bool :=
  let table := refinementTable e.incidence e.original
  decide (AdmissibleAssignment (modelTable e.incidence) e.original) &&
    ((table.all fun ms => decide (ms ≠ [])) &&
      checkResidualRows e table (assignmentsFor table) e.outcomes)

theorem checkResidualEntry_original (e : ResidualEntry) (h : checkResidualEntry e = true) :
    AdmissibleAssignment (modelTable e.incidence) e.original :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

theorem checkResidualEntry_nonempty (e : ResidualEntry) (h : checkResidualEntry e = true) :
    ∀ ms ∈ refinementTable e.incidence e.original, ms ≠ [] := by
  have hh := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1
  simpa only [List.all_eq_true, decide_eq_true_eq] using hh

theorem checkResidualRows_sound (e : ResidualEntry) (table : List (List Model))
    (rows : List Assignment) (codes : List Nat)
    (h : checkResidualRows e table rows codes = true) :
    ∀ a ∈ rows, ∃ code ∈ codes, ResidualOutcomeValid e table a code := by
  induction rows generalizing codes with
  | nil => simp
  | cons a rest ih =>
    cases codes with
    | nil => simp [checkResidualRows] at h
    | cons code codes =>
      have hh := Bool.and_eq_true_iff.mp h
      have hv : ResidualOutcomeValid e table a code := of_decide_eq_true hh.1
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨code, List.mem_cons_self, hv⟩
      · obtain ⟨k, hk, hvalid⟩ := ih codes hh.2 b hb
        exact ⟨k, List.mem_cons_of_mem code hk, hvalid⟩

def ResidualCovered (e : ResidualEntry) (a : Assignment) : Prop :=
  let table := refinementTable e.incidence e.original
  (∃ t, IsSupportTrail e.incidence table a t) ∨
    HullExcluded e.incidence table a ∨ SharedCornerInput e.incidence table a ∨
    NotchInput e.incidence table a e.notch ∨
    HasAlternativeTrails e.incidence table a e.alternatives

theorem checkResidualEntry_sound (e : ResidualEntry) (h : checkResidualEntry e = true)
    (a : Assignment) (ha : a ∈ assignmentsFor (refinementTable e.incidence e.original)) :
    ResidualCovered e a := by
  obtain ⟨code, _, hc⟩ := checkResidualRows_sound e (refinementTable e.incidence e.original)
    (assignmentsFor (refinementTable e.incidence e.original)) e.outcomes
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2 a ha
  cases code with
  | zero => exact Or.inr (Or.inl hc)
  | succ code =>
    cases code with
    | zero => exact Or.inr (Or.inr (Or.inl hc))
    | succ code =>
      cases code with
      | zero => exact Or.inr (Or.inr (Or.inr (Or.inl hc)))
      | succ code =>
        cases code with
        | zero => exact Or.inr (Or.inr (Or.inr (Or.inr hc)))
        | succ j => exact Or.inl ⟨e.trails.getD j [], hc.2⟩

end Ununfoldability.Vertex.Minima
