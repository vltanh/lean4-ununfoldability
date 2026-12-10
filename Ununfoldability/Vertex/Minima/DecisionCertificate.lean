module

public import Ununfoldability.Vertex.Minima.DecisionDomain

@[expose] public section

/-!
# Compressed exhaustive replay

Each branch exhausts a face's current model choices by separating one value
from its erasure. A support leaf covers an entire Cartesian box. Exclusion
and residual leaves must be singleton boxes. Thus compression changes neither
the quantified assignments nor the geometric obligations.
-/

namespace Ununfoldability.Vertex.Minima

def checkDomainSubset (domain box : Box) : Bool :=
  (List.range domain.length).all fun f =>
    (domain.getD f []).all fun j => decide (j ∈ box.getD f [])

theorem checkDomainSubset_iff (domain box : Box) :
    checkDomainSubset domain box = true ↔
      ∀ f ∈ List.range domain.length, ∀ j ∈ domain.getD f [], j ∈ box.getD f [] := by
  simp [checkDomainSubset, List.all_eq_true]

def checkSingletons (domain : Box) : Bool :=
  domain.all fun xs => decide (xs.length = 1)

theorem checkSingletons_iff (domain : Box) :
    checkSingletons domain = true ↔ ∀ xs ∈ domain, xs.length = 1 := by
  simp [checkSingletons, List.all_eq_true]

def singletonChoice (domain : Box) : Assignment := domain.map (fun xs => xs.getD 0 0)

def checkDecisionCore (g : Incidence) (table : List (List Model))
    (boxes : LookupTree Box) (residuals : List Assignment) (trailCount : Nat)
    (domain : Box) : Decision → Bool
  | .empty => decide ([] ∈ domain)
  | .trail j => decide (j < trailCount) && checkDomainSubset domain (boxes.lookup j [])
  | .hull => checkSingletons domain &&
      decide (HullExcluded g table (singletonChoice domain))
  | .corner => checkSingletons domain &&
      decide (CubicCornerExcluded g table (singletonChoice domain))
  | .residual => checkSingletons domain && decide (singletonChoice domain ∈ residuals)
  | .branch f j yes no => decide (f < domain.length) && decide (j ∈ domain.getD f []) &&
      checkDecisionCore g table boxes residuals trailCount (domain.set f [j]) yes &&
      checkDecisionCore g table boxes residuals trailCount (domain.set f ((domain.getD f []).erase j)) no
  | .split f choices yes no => decide (f < domain.length) &&
      checkDecisionCore g table boxes residuals trailCount
        (domain.set f ((domain.getD f []).filter choices.contains)) yes &&
      checkDecisionCore g table boxes residuals trailCount
        (domain.set f ((domain.getD f []).filter (fun j => !choices.contains j))) no

/-- Extract the small replay context once. Recursive calls do not carry the
whole entry, its proof data, or the complete decision tree. -/
def checkDecision (e : Entry) (domain : Box) (tree : Decision) : Bool :=
  checkDecisionCore e.incidence (modelTable e.incidence) e.boxLookup e.residuals e.trails.size domain tree

/-- Combine small independently kernel-checked subtrees without normalizing
the complete decision tree again. -/
theorem checkDecision_split_of_checks (e : Entry) (domain : Box)
    (f : Nat) (choices : List Nat) (yes no : Decision) (hf : f < domain.length)
    (hy : checkDecision e (domain.set f ((domain.getD f []).filter choices.contains)) yes = true)
    (hn : checkDecision e
      (domain.set f ((domain.getD f []).filter (fun j => !choices.contains j))) no = true) :
    checkDecision e domain (.split f choices yes no) = true := by
  exact Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨by simp [hf], hy⟩, hn⟩

theorem checkDecision_sound (e : Entry)
    (hw : checkWitnesses e.incidence (modelTable e.incidence) e.trails e.boxes = true)
    (hl : LookupTree.checkAgreement e.boxLookup e.boxes e.trails.size [] = true)
    (tree : Decision) (domain : Box) (a : Assignment)
    (hlen : domain.length = e.incidence.faces.length)
    (ha : Fits a domain) (h : checkDecision e domain tree = true) :
    Covered e.incidence e.residuals a := by
  induction tree generalizing domain a with
  | empty => exact False.elim (fits_no_empty ha (of_decide_eq_true h))
  | trail j =>
    have hh := Bool.and_eq_true_iff.mp h
    have hj : j < e.trails.size := of_decide_eq_true hh.1
    have hget := LookupTree.checkAgreement_sound e.boxLookup e.boxes e.trails.size [] hl j hj
    have hsub : checkDomainSubset domain (e.boxes.getD j []) = true := by
      simpa only [hget] using hh.2
    exact Or.inl ⟨e.trails.getD j [],
      supportTrail_of_box e.incidence (modelTable e.incidence) a
        (e.trails.getD j []) (e.boxes.getD j [])
        (checkWitnesses_sound e.incidence (modelTable e.incidence) e.trails e.boxes hw j hj)
        (fits_subset ha hlen ((checkDomainSubset_iff domain (e.boxes.getD j [])).mp hsub))⟩
  | hull =>
    have hh := Bool.and_eq_true_iff.mp h
    have heq := fits_unique_of_singletons ha ((checkSingletons_iff domain).mp hh.1)
    rw [heq]
    exact Or.inr (Or.inl (of_decide_eq_true hh.2))
  | corner =>
    have hh := Bool.and_eq_true_iff.mp h
    have heq := fits_unique_of_singletons ha ((checkSingletons_iff domain).mp hh.1)
    rw [heq]
    exact Or.inr (Or.inr (Or.inl (of_decide_eq_true hh.2)))
  | residual =>
    have hh := Bool.and_eq_true_iff.mp h
    have heq := fits_unique_of_singletons ha ((checkSingletons_iff domain).mp hh.1)
    rw [heq]
    exact Or.inr (Or.inr (Or.inr (of_decide_eq_true hh.2)))
  | branch f j yes no ihyes ihno =>
    have hh := Bool.and_eq_true_iff.mp h
    have hh' := Bool.and_eq_true_iff.mp hh.1
    rcases fits_split ha f j with hyes | hno
    · exact ihyes (domain.set f [j]) a (by simpa using hlen) hyes hh'.2
    · exact ihno (domain.set f ((domain.getD f []).erase j)) a
        (by simpa using hlen) hno hh.2
  | split f choices yes no ihyes ihno =>
    have hh := Bool.and_eq_true_iff.mp h
    have hh' := Bool.and_eq_true_iff.mp hh.1
    rcases fits_set_filter_split ha f choices.contains with hyes | hno
    · exact ihyes (domain.set f ((domain.getD f []).filter choices.contains)) a
        (by simpa using hlen) hyes hh'.2
    · exact ihno (domain.set f ((domain.getD f []).filter (fun j => !choices.contains j))) a
        (by simpa using hlen) hno hh.2

def modelDomain (g : Incidence) : Box :=
  (modelTable g).map (fun ms => List.range ms.length)

def checkTreeEntry (e : Entry) : Bool :=
  checkWitnesses e.incidence (modelTable e.incidence) e.trails e.boxes &&
    (LookupTree.checkAgreement e.boxLookup e.boxes e.trails.size [] &&
      checkDecision e (modelDomain e.incidence) e.tree)

/-- The compressed replay proves exactly the same semantic disjunction as
the explicit-row replay, for every admissible assignment, without enumerating
the full Cartesian product inside the kernel. -/
theorem checkTreeEntry_sound (e : Entry) (h : checkTreeEntry e = true)
    (a : Assignment) (ha : a ∈ assignments e.incidence) :
    Covered e.incidence e.residuals a := by
  have hh := Bool.and_eq_true_iff.mp h
  have hh' := Bool.and_eq_true_iff.mp hh.2
  exact checkDecision_sound e hh.1 hh'.1 e.tree (modelDomain e.incidence) a
    (by simp [modelDomain, modelTable])
    (fits_modelDomain ((mem_assignments e.incidence a).mp ha)) hh'.2

end Ununfoldability.Vertex.Minima
