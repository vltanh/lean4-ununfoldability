module

public import Ununfoldability.Vertex.Minima.TriangulationSearch
public import Ununfoldability.Vertex.Minima.Incidence

@[expose] public section

/-! Literal leaf witnesses for the normalized-star search.  Every witness
contains its vertex permutation and exact image of the triangle set.
The executable checker does not trust an external isomorphism decision.
Uncompiled draft. -/

namespace Ununfoldability.Vertex.Minima.TriangulationSearch

def linkAdjacent (P : Complex) (v a b : Nat) : Prop :=
  a ≠ b ∧ ∃ t ∈ P, v ∈ t ∧ a ∈ t ∧ b ∈ t

instance (P : Complex) (v a b : Nat) : Decidable (linkAdjacent P v a b) := by
  unfold linkAdjacent
  infer_instance

def linkStep (n : Nat) (P : Complex) (v : Nat) (reached : Finset Nat) : Finset Nat :=
  reached ∪ (neighbors n P v).filter fun b =>
    ∃ a ∈ reached, linkAdjacent P v a b

def linkReach (n : Nat) (P : Complex) (v start : Nat) : Nat → Finset Nat
  | 0 => {start}
  | k + 1 => linkStep n P v (linkReach n P v start k)

/-- Every original vertex has a nonempty connected cycle as its link. -/
def CyclicLinks (n : Nat) (P : Complex) : Prop :=
  ∀ v ∈ Finset.range n,
    (neighbors n P v).Nonempty ∧
    (∀ a ∈ neighbors n P v,
      ((neighbors n P v).filter fun b => linkAdjacent P v a b).card = 2) ∧
    ∀ a ∈ neighbors n P v, ∀ b ∈ neighbors n P v,
      b ∈ linkReach n P v a n

instance (n : Nat) (P : Complex) : Decidable (CyclicLinks n P) := by
  unfold CyclicLinks
  infer_instance

def ClosedCandidate (n : Nat) (P : Complex) : Prop :=
  P.card = 2 * n - 4 ∧ CyclicLinks n P

instance (n : Nat) (P : Complex) : Decidable (ClosedCandidate n P) := by
  unfold ClosedCandidate
  infer_instance

def incidenceTriangles (g : Incidence) : Complex :=
  (g.faces.map List.toFinset).toFinset

structure CensusTarget where
  name : String
  incidence : Incidence
  deriving DecidableEq

structure LeafWitness where
  vertices : Nat
  degree : Nat
  source : Complex
  target : Nat
  permutation : List Nat
  deriving DecidableEq

def renameTriangle (p : List Nat) (t : Triangle) : Triangle :=
  t.image fun v => p.getD v 0

def renameComplex (p : List Nat) (P : Complex) : Complex := P.image (renameTriangle p)

def ValidWitness (targets : List CensusTarget) (w : LeafWitness) : Prop :=
  w.target < targets.length ∧
  w.permutation.Perm (List.range w.vertices) ∧
  let g := (targets.getD w.target ⟨"", ⟨0, [], []⟩⟩).incidence
  g.vertices = w.vertices ∧ renameComplex w.permutation w.source = incidenceTriangles g

instance (targets : List CensusTarget) (w : LeafWitness) :
    Decidable (ValidWitness targets w) := by
  unfold ValidWitness
  infer_instance

def lookup (targets : List CensusTarget) (witnesses : List LeafWitness)
    (n : Nat) (P : Complex) : Bool := witnesses.any fun w =>
  decide (w.vertices = n ∧ w.source = P ∧ ValidWitness targets w)

/-- Closed pseudocomplexes with unused vertices or disconnected links are
not triangulations of the requested order.  Genuine targets satisfy this
test; their table membership is therefore checked by `lookup`. -/
def accept (targets : List CensusTarget) (witnesses : List LeafWitness)
    (n : Nat) (P : Complex) : Bool :=
  if ClosedCandidate n P then lookup targets witnesses n P else true

theorem lookup_sound {targets : List CensusTarget} {witnesses : List LeafWitness}
    {n : Nat} {P : Complex} (h : lookup targets witnesses n P = true) :
    ∃ w ∈ witnesses, w.vertices = n ∧ w.source = P ∧ ValidWitness targets w := by
  simpa only [lookup, List.any_eq_true, decide_eq_true_eq] using h

theorem checked_normalized_target
    {targets : List CensusTarget} {witnesses : List LeafWitness}
    {n d : Nat} {T : Complex}
    (hd : 0 < d) (hseed : fan d ⊆ T)
    (hvalid : PartialValid n d (fan d) T)
    (hclosed : ∀ e ∈ allEdges n, edgeCount T e = 0 ∨ edgeCount T e = 2)
    (hdual : DualConnected n T) (hsize : T.card = 2 * n - 4)
    (hlinks : CyclicLinks n T)
    (hcheck : check n d (fan d) (accept targets witnesses n)
      (2 * n - 4) (fan d) = true) :
    ∃ w ∈ witnesses, w.vertices = n ∧ w.source = T ∧ ValidWitness targets w := by
  have hc : ClosedCandidate n T := ⟨hsize, hlinks⟩
  have ha := normalized_target_accepted hd hseed hvalid hclosed hdual hsize hcheck
  exact lookup_sound (by simpa only [accept, hc, ↓reduceIte] using ha)

end Ununfoldability.Vertex.Minima.TriangulationSearch
