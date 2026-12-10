module

public import Ununfoldability.Vertex.Minima.Certificate
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.SDiff

@[expose] public section

/-!
# What the conservative model enumeration contains

The certificate's `choose` function enumerates exactly the subsequences of
the requested length. Thus every triangular hull on original face vertices,
and every four-port witness in the original cyclic order, occurs in the
model table. These are enumeration theorems. The geometric correspondence
between a simple polygon's boundary order and its hull order is separate.
-/

namespace Ununfoldability.Vertex.Minima

theorem mem_choose_iff_mem_sublistsLen {α : Type}
    (cycle : List α) (n : Nat) (hull : List α) :
    hull ∈ choose n cycle ↔ hull ∈ cycle.sublistsLen n := by
  induction cycle generalizing n hull with
  | nil => cases n <;> simp [choose]
  | cons v cycle ih =>
    cases n with
    | zero => simp [choose]
    | succ n =>
      simp [choose, List.sublistsLen_succ_cons, ih, or_comm]

/-- No geometric witness is lost by the lexicographic subset enumeration. -/
theorem mem_choose_iff {α : Type} (cycle : List α) (n : Nat) (hull : List α) :
    hull ∈ choose n cycle ↔ hull.Sublist cycle ∧ hull.length = n := by
  rw [mem_choose_iff_mem_sublistsLen, List.mem_sublistsLen]

theorem triangularModel_mem_modelsFor {cycle hull : List Nat}
    (hsub : hull.Sublist cycle) (hlen : hull.length = 3) :
    triangularModel cycle hull ∈ modelsFor cycle := by
  unfold modelsFor
  split_ifs with hc
  · have heq : hull = cycle := hsub.eq_of_length (hlen.trans hc.symm)
    simp [heq]
  · exact List.mem_append_left _ (List.mem_map.mpr
      ⟨hull, (mem_choose_iff cycle 3 hull).mpr ⟨hsub, hlen⟩, rfl⟩)

theorem fourPortModel_mem_modelsFor {cycle hull : List Nat}
    (hsub : hull.Sublist cycle) (hlen : hull.length = 4) :
    fourPortModel hull ∈ modelsFor cycle := by
  have hlength := hsub.length_le
  have hc : cycle.length ≠ 3 := by omega
  simp only [modelsFor, hc, ↓reduceIte]
  exact List.mem_append_right _ (List.mem_map.mpr
    ⟨hull, (mem_choose_iff cycle 4 hull).mpr ⟨hsub, hlen⟩, rfl⟩)

theorem allPairs_endpoints {hull : List Nat} (hnodup : hull.Nodup)
    {p : Pair} (hp : p ∈ allPairs hull) :
    p.1 ∈ hull ∧ p.2 ∈ hull ∧ p.1 ≠ p.2 := by
  obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hp
  obtain ⟨hsub, hlen⟩ := (mem_choose_iff hull 2 pair).mp hpair
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hlen
  have ha : a ∈ hull := hsub.subset (by simp)
  have hb : b ∈ hull := hsub.subset (by simp)
  have hab : a ≠ b := by simpa using hnodup.sublist hsub
  by_cases h : a ≤ b
  · simpa [orderedPair, min_eq_left h, max_eq_right h] using And.intro ha ⟨hb, hab⟩
  · have h' : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_ge h)
    simpa [orderedPair, min_eq_right h', max_eq_left h'] using And.intro hb ⟨ha, hab.symm⟩

/-- A geometric support relation on all distinct chosen hull vertices is
also true of every pair stored in the triangular model. -/
theorem triangularModel_pairs_supported (cycle hull : List Nat)
    (hnodup : hull.Nodup) (R : Nat → Nat → Prop)
    (hR : ∀ a ∈ hull, ∀ b ∈ hull, a ≠ b → R a b) :
    ∀ p ∈ (triangularModel cycle hull).pairs, R p.1 p.2 := by
  intro p hp
  obtain ⟨ha, hb, hne⟩ := allPairs_endpoints hnodup hp
  exact hR p.1 ha p.2 hb hne

/-- List the chosen original vertex labels in their original boundary order. -/
def hullInCycle (cycle : List Nat) (hull : Finset Nat) : List Nat :=
  cycle.filter fun v => v ∈ hull

theorem hullInCycle_toFinset (cycle : List Nat) (hull : Finset Nat)
    (hsub : ∀ v ∈ hull, v ∈ cycle) :
    (hullInCycle cycle hull).toFinset = hull := by
  ext v
  simp only [List.mem_toFinset, hullInCycle, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun hv => ⟨hsub v hv, hv⟩⟩

theorem hullInCycle_length (cycle : List Nat) (hull : Finset Nat)
    (hnodup : cycle.Nodup) (hsub : ∀ v ∈ hull, v ∈ cycle) :
    (hullInCycle cycle hull).length = hull.card := by
  have hn : (hullInCycle cycle hull).Nodup := hnodup.filter _
  rw [← List.toFinset_card_of_nodup hn, hullInCycle_toFinset cycle hull hsub]

/-- Every possible triangular actual hull gives an enumerated model, with
exactly the other original labels marked as omissions. -/
theorem exists_triangular_model_for_hull (cycle : List Nat) (hull : Finset Nat)
    (hnodup : cycle.Nodup) (hsub : ∀ v ∈ hull, v ∈ cycle)
    (hcard : hull.card = 3) :
    ∃ m ∈ modelsFor cycle,
      m.hull.toFinset = hull ∧ m.omitted.toFinset = cycle.toFinset \ hull ∧
      m.pairs = allPairs m.hull ∧ m.hull.Nodup := by
  let ordered := hullInCycle cycle hull
  have hordered : ordered.toFinset = hull := hullInCycle_toFinset cycle hull hsub
  have hlength : ordered.length = 3 := (hullInCycle_length cycle hull hnodup hsub).trans hcard
  refine ⟨triangularModel cycle ordered,
    triangularModel_mem_modelsFor (List.filter_sublist) hlength, hordered, ?_,
    rfl, hnodup.filter _⟩
  ext v
  have hm : v ∈ ordered ↔ v ∈ hull := by
    rw [← hordered, List.mem_toFinset]
  simp [triangularModel, hm]

/-- The triangular-hull geometric case is represented without a model-index
assumption: every stored pair satisfies the supplied actual support relation. -/
theorem exists_supported_triangular_model (cycle : List Nat) (hull : Finset Nat)
    (hnodup : cycle.Nodup) (hsub : ∀ v ∈ hull, v ∈ cycle)
    (hcard : hull.card = 3) (R : Nat → Nat → Prop)
    (hR : ∀ a ∈ hull, ∀ b ∈ hull, a ≠ b → R a b) :
    ∃ m ∈ modelsFor cycle, m.hull.toFinset = hull ∧
      m.omitted.toFinset = cycle.toFinset \ hull ∧
      ∀ p ∈ m.pairs, R p.1 p.2 := by
  obtain ⟨m, hm, hverts, homit, hpairs, hn⟩ :=
    exists_triangular_model_for_hull cycle hull hnodup hsub hcard
  refine ⟨m, hm, hverts, homit, ?_⟩
  intro p hp
  obtain ⟨ha, hb, hne⟩ := allPairs_endpoints hn (hpairs ▸ hp)
  apply hR p.1 _ p.2 _ hne
  · rw [← hverts, List.mem_toFinset]
    exact ha
  · rw [← hverts, List.mem_toFinset]
    exact hb

end Ununfoldability.Vertex.Minima
