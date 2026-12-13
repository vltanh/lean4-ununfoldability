module

public import Ununfoldability.Vertex.Minima.Certificate
public import Mathlib.Data.List.Perm.Subperm

@[expose] public section

/-!
# Bit masks of small labels

A finite set of labels is a bit mask, with label `k` at bit `k`. An ordered
pair `(a, b)` with `b` below sixteen is the label `16 * a + b`.
-/

namespace Ununfoldability.Vertex.Minima

def keyMask : List Nat → Nat
  | [] => 0
  | k :: ks => (1 <<< k) ||| keyMask ks

theorem testBit_keyMask (l : List Nat) (k : Nat) : (keyMask l).testBit k = decide (k ∈ l) := by
  induction l with
  | nil => simp [keyMask]
  | cons x xs ih =>
    rw [keyMask, Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp [List.mem_cons, eq_comm]

def pairKey (p : Pair) : Nat := p.1 * 16 + p.2

theorem pairKey_inj {p q : Pair} (hp : p.2 < 16) (hq : q.2 < 16)
    (h : pairKey p = pairKey q) : p = q := by
  unfold pairKey at h
  have h1 : p.1 = q.1 := by omega
  have h2 : p.2 = q.2 := by omega
  exact Prod.ext h1 h2

def pairMask (l : List Pair) : Nat := keyMask (l.map pairKey)

theorem mem_iff_pairMask {l : List Pair} (hl : ∀ q ∈ l, q.2 < 16) {p : Pair} (hp : p.2 < 16) :
    p ∈ l ↔ (pairMask l).testBit (pairKey p) = true := by
  rw [pairMask, testBit_keyMask, decide_eq_true_iff, List.mem_map]
  constructor
  · intro h
    exact ⟨p, h, rfl⟩
  · rintro ⟨q, hq, hk⟩
    rwa [← pairKey_inj (hl q hq) hp hk]

theorem count_map_pairKey {l : List Pair} (hl : ∀ q ∈ l, q.2 < 16) {p : Pair} (hp : p.2 < 16) :
    (l.map pairKey).count (pairKey p) = l.count p := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.count_cons, List.count_cons,
      ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))]
    congr 1
    by_cases hx : x = p
    · simp [hx]
    · have : pairKey x ≠ pairKey p := fun h => hx (pairKey_inj (hl x List.mem_cons_self) hp h)
      simp [hx, this]

theorem mem_iff_of_pairMask_eq {l l' : List Pair} (hl : ∀ q ∈ l, q.2 < 16)
    (hl' : ∀ q ∈ l', q.2 < 16) (h : pairMask l = pairMask l') (p : Pair) : p ∈ l ↔ p ∈ l' := by
  constructor
  · intro hp
    have hp16 := hl p hp
    rw [mem_iff_pairMask hl' hp16, ← h]
    exact (mem_iff_pairMask hl hp16).mp hp
  · intro hp
    have hp16 := hl' p hp
    rw [mem_iff_pairMask hl hp16, h]
    exact (mem_iff_pairMask hl' hp16).mp hp

/-- No repeated entry, every entry below `bound`, none in `seen`. -/
def nodupBelow (bound : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | seen, v :: vs => Nat.blt v bound && !(seen.testBit v) &&
      nodupBelow bound (seen ||| 1 <<< v) vs

theorem nodupBelow_sound (bound : Nat) :
    ∀ (l : List Nat) (seen : Nat), nodupBelow bound seen l = true →
      l.Nodup ∧ (∀ v ∈ l, v < bound) ∧ ∀ v ∈ l, seen.testBit v = false
  | [], _, _ => ⟨List.nodup_nil, by simp, by simp⟩
  | v :: vs, seen, h => by
    simp only [nodupBelow, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨hv, hs⟩, hrest⟩ := h
    obtain ⟨h1, h2, h3⟩ := nodupBelow_sound bound vs _ hrest
    have hbit : ∀ x, (seen ||| 1 <<< v).testBit x = (seen.testBit x || decide (v = x)) := by
      intro x
      rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
    refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, h1⟩, ?_, ?_⟩
    · have := h3 v hm
      rw [hbit] at this
      simp at this
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hv
      · exact h2 x hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hs
      · have := h3 x hx
        rw [hbit] at this
        exact (Bool.or_eq_false_iff.mp this).1

/-- The bits of `a` outside `b`. -/
def diff (a b : Nat) : Nat := a ^^^ (a &&& b)

theorem testBit_diff (a b i : Nat) : (diff a b).testBit i = (a.testBit i && !b.testBit i) := by
  unfold diff
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl

theorem perm_of_nodupBelow {p : List Nat} {n : Nat} (h : nodupBelow n 0 p = true)
    (hl : p.length = n) : p.Perm (List.range n) := by
  obtain ⟨hnd, hlt, -⟩ := nodupBelow_sound n p 0 h
  have hsub : p.Subperm (List.range n) :=
    hnd.subperm fun x hx => List.mem_range.mpr (hlt x hx)
  exact hsub.perm_of_length_le (by simp [hl])

end Ununfoldability.Vertex.Minima
