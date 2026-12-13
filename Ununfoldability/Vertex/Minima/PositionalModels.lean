module

public import Ununfoldability.Vertex.Noncrossing

@[expose] public section

/-!
# Support models by boundary position

The models of a face cycle `c` of length `k` are the models of the standard
cycle `0, 1, …, k - 1` with every label `i` replaced by `c[i]`. Facts about
models can therefore be tabulated once for each cycle length and read by
boundary position, instead of rebuilding the model list of every face.
-/

namespace Ununfoldability.Vertex.Minima

theorem orderedPair_comm' (u v : Nat) : orderedPair u v = orderedPair v u := by
  unfold orderedPair
  rw [Nat.min_comm, Nat.max_comm]

theorem choose_map {α β : Type} (g : α → β) :
    ∀ (n : Nat) (l : List α), choose n (l.map g) = (choose n l).map (List.map g)
  | 0, _ => by simp [choose]
  | _ + 1, [] => by simp [choose]
  | n + 1, a :: as => by
    simp only [List.map_cons, choose, List.map_append, List.map_map, choose_map g n as,
      choose_map g (n + 1) as]
    rfl

theorem length_of_mem_choose {α : Type} :
    ∀ {n : Nat} {l s : List α}, s ∈ choose n l → s.length = n
  | 0, _, s, h => by simp [choose] at h; simp [h]
  | _ + 1, [], _, h => by simp [choose] at h
  | n + 1, a :: as, s, h => by
    simp only [choose, List.mem_append, List.mem_map] at h
    rcases h with ⟨t, ht, rfl⟩ | h
    · simp [length_of_mem_choose ht]
    · exact length_of_mem_choose h

theorem sublist_of_mem_choose {α : Type} :
    ∀ {n : Nat} {l s : List α}, s ∈ choose n l → s.Sublist l
  | 0, _, s, h => by simp [choose] at h; simp [h]
  | _ + 1, [], _, h => by simp [choose] at h
  | n + 1, a :: as, s, h => by
    simp only [choose, List.mem_append, List.mem_map] at h
    rcases h with ⟨t, ht, rfl⟩ | h
    · exact (sublist_of_mem_choose ht).cons_cons a
    · exact (sublist_of_mem_choose h).cons a

/-- Replace every boundary label of a model. -/
def Model.relabel (g : Nat → Nat) (m : Model) : Model :=
  ⟨m.pairs.map fun p => orderedPair (g p.1) (g p.2), m.omitted.map g, m.hull.map g⟩

theorem relabel_orderedPair (g : Nat → Nat) (a b : Nat) :
    orderedPair (g (orderedPair a b).1) (g (orderedPair a b).2) = orderedPair (g a) (g b) := by
  unfold orderedPair
  rcases Nat.le_total a b with h | h
  · simp [Nat.min_eq_left h, Nat.max_eq_right h]
  · simp only [Nat.min_eq_right h, Nat.max_eq_left h]
    exact orderedPair_comm' _ _

theorem allPairs_map (g : Nat → Nat) (h : List Nat) :
    allPairs (h.map g) = (allPairs h).map fun p => orderedPair (g p.1) (g p.2) := by
  unfold allPairs
  rw [choose_map, List.map_map, List.map_map]
  apply List.map_congr_left
  intro s hs
  have hlen := length_of_mem_choose hs
  match s, hlen with
  | [a, b], _ =>
    simp only [Function.comp, List.map_cons, List.map_nil, List.getD_cons_zero,
      List.getD_cons_succ]
    exact (relabel_orderedPair g a b).symm

theorem contains_map_of_injOn {g : Nat → Nat} {k : Nat}
    (hg : ∀ x < k, ∀ y < k, g x = g y → x = y) {h : List Nat} (hh : ∀ x ∈ h, x < k)
    {i : Nat} (hi : i < k) : (h.map g).contains (g i) = h.contains i := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨x, hx, hgx⟩
    rw [← hg x (hh x hx) i hi hgx]
    exact hx
  · intro hm
    exact ⟨i, hm, rfl⟩

theorem triangularModel_relabel {g : Nat → Nat} {k : Nat}
    (hg : ∀ x < k, ∀ y < k, g x = g y → x = y) {h : List Nat} (hh : ∀ x ∈ h, x < k) :
    triangularModel ((List.range k).map g) (h.map g) =
      Model.relabel g (triangularModel (List.range k) h) := by
  simp only [triangularModel, Model.relabel, allPairs_map, List.filter_map]
  congr 2
  apply List.filter_congr
  intro i hi
  simp only [Function.comp]
  rw [contains_map_of_injOn hg hh (List.mem_range.mp hi)]

theorem fourPortModel_relabel (g : Nat → Nat) {h : List Nat} (hh : h.length = 4) :
    fourPortModel (h.map g) = Model.relabel g (fourPortModel h) := by
  match h, hh with
  | [a, b, c, d], _ =>
    simp only [fourPortModel, Model.relabel, List.map_cons, List.map_nil,
      List.getD_cons_zero, List.getD_cons_succ, relabel_orderedPair]

/-- The models of a simple cycle are the positional models relabeled by the cycle. -/
theorem modelsFor_relabel {c : List Nat} (hc : c.Nodup) :
    modelsFor c = (modelsFor (List.range c.length)).map (Model.relabel (c.getD · 0)) := by
  set k := c.length with hk
  set g : Nat → Nat := (c.getD · 0) with hgdef
  have hmap : (List.range k).map g = c := by
    apply List.ext_getElem
    · simp [hk]
    · intro i h1 h2
      simp [hgdef, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  have hg : ∀ x < k, ∀ y < k, g x = g y → x = y := by
    intro x hx y hy hxy
    simp only [hgdef, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx,
      List.getElem?_eq_getElem hy, Option.getD_some] at hxy
    exact (hc.getElem_inj).mp hxy
  have hsub : ∀ {n : Nat} {s : List Nat}, s ∈ choose n (List.range k) → ∀ x ∈ s, x < k :=
    fun hs x hx => List.mem_range.mp ((sublist_of_mem_choose hs).subset hx)
  conv_lhs => rw [← hmap]
  unfold modelsFor
  simp only [List.length_map, List.length_range]
  split
  · simp only [List.map_cons, List.map_nil]
    exact congrArg (· :: []) (triangularModel_relabel hg (fun x hx => List.mem_range.mp hx))
  · rw [choose_map, choose_map, List.map_append, List.map_map, List.map_map, List.map_map,
      List.map_map]
    congr 1
    · apply List.map_congr_left
      intro s hs
      exact triangularModel_relabel hg (hsub hs)
    · apply List.map_congr_left
      intro s hs
      exact fourPortModel_relabel g (length_of_mem_choose hs)

theorem length_modelsFor_relabel {c : List Nat} (hc : c.Nodup) :
    (modelsFor c).length = (modelsFor (List.range c.length)).length := by
  rw [modelsFor_relabel hc, List.length_map]

theorem getD_modelsFor_relabel {c : List Nat} (hc : c.Nodup) {m : Nat}
    (hm : m < (modelsFor (List.range c.length)).length) :
    (modelsFor c).getD m default =
      Model.relabel (c.getD · 0) ((modelsFor (List.range c.length)).getD m default) := by
  rw [modelsFor_relabel hc, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_eq_getElem hm]
  rfl

/-! ## Positional tables -/

/-- Bits `start + m` for the models `m` that contain the pair `p`. -/
def pairBits (p : Pair) : List Model → Nat → Nat
  | [], _ => 0
  | m :: ms, j => (if m.pairs.contains p then 1 <<< j else 0) ||| pairBits p ms (j + 1)

theorem testBit_pairBits (p : Pair) :
    ∀ (ms : List Model) (j b : Nat), (pairBits p ms j).testBit b = true →
      j ≤ b ∧ b - j < ms.length ∧ p ∈ (ms.getD (b - j) default).pairs
  | [], _, _, h => by simp [pairBits] at h
  | m :: ms, j, b, h => by
    simp only [pairBits, Nat.testBit_or] at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · split at h
      · rename_i hc
        rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h
        have hb : j = b := of_decide_eq_true h
        subst hb
        simp only [Nat.le_refl, Nat.sub_self, List.length_cons, Nat.zero_lt_succ,
          List.getD_cons_zero, true_and]
        exact List.contains_iff_mem.mp hc
      · simp at h
    · obtain ⟨hj, hlt, hp⟩ := testBit_pairBits p ms (j + 1) b h
      refine ⟨by omega, by simp; omega, ?_⟩
      have heq : b - j = (b - (j + 1)) + 1 := by omega
      rw [heq, List.getD_cons_succ]
      exact hp

theorem pairBits_lt (p : Pair) :
    ∀ (ms : List Model) (j : Nat), pairBits p ms j < 2 ^ (j + ms.length)
  | [], j => by simp [pairBits]; exact Nat.two_pow_pos _
  | m :: ms, j => by
    simp only [pairBits, List.length_cons]
    apply Nat.or_lt_two_pow
    · split
      · rw [Nat.one_shiftLeft]
        exact Nat.pow_lt_pow_right (by decide) (by omega)
      · exact Nat.two_pow_pos _
    · have := pairBits_lt p ms (j + 1)
      rwa [show j + 1 + ms.length = j + (ms.length + 1) by omega] at this

/-- The models of the standard cycle of length `k` containing the positional pair. -/
def supportBits (k i j : Nat) : Nat := pairBits (orderedPair i j) (modelsFor (List.range k)) 0

/-- Corner condition of `forcedCorner`, by boundary position. -/
def cornerAt (k p : Nat) (m : Model) : Bool :=
  m.omitted.contains p && m.hull.contains ((p + k - 1) % k) && m.hull.contains ((p + 1) % k)

def cornerBitsFrom (k p : Nat) : List Model → Nat → Nat
  | [], _ => 0
  | m :: ms, j => (if cornerAt k p m then 1 <<< j else 0) ||| cornerBitsFrom k p ms (j + 1)

theorem testBit_cornerBitsFrom (k p : Nat) :
    ∀ (ms : List Model) (j b : Nat), (cornerBitsFrom k p ms j).testBit b = true →
      j ≤ b ∧ b - j < ms.length ∧ cornerAt k p (ms.getD (b - j) default) = true
  | [], _, _, h => by simp [cornerBitsFrom] at h
  | m :: ms, j, b, h => by
    simp only [cornerBitsFrom, Nat.testBit_or] at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · split at h
      · rename_i hc
        rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h
        have hb : j = b := of_decide_eq_true h
        subst hb
        simpa using hc
      · simp at h
    · obtain ⟨hj, hlt, hp⟩ := testBit_cornerBitsFrom k p ms (j + 1) b h
      refine ⟨by omega, by simp; omega, ?_⟩
      have heq : b - j = (b - (j + 1)) + 1 := by omega
      rw [heq, List.getD_cons_succ]
      exact hp

/-- The models of the standard cycle of length `k` forcing a corner at position `p`. -/
def cornerBits (k p : Nat) : Nat := cornerBitsFrom k p (modelsFor (List.range k)) 0

/-- Read the `w`-bit field number `i` of a packed table. -/
def field (table i w : Nat) : Nat := (table >>> (i * w)) &&& ((1 <<< w) - 1)

theorem testBit_field {table i w b : Nat} (h : (field table i w).testBit b = true) :
    b < w ∧ table.testBit (i * w + b) = true := by
  simp only [field, Nat.testBit_and, Nat.testBit_shiftRight, Nat.one_shiftLeft,
    Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.2, h.1⟩

theorem field_lt (table i w : Nat) : field table i w < 2 ^ w := by
  unfold field
  rw [Nat.one_shiftLeft]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (Nat.sub_lt (Nat.two_pow_pos _) (by decide))

/-- Key of an ordered pair of boundary positions on a cycle of length `k`. -/
def supportKey (k i j : Nat) : Nat := (k * 8 + i) * 8 + j

/-- Number of models of a cycle of length `k`. -/
def modelCount (k : Nat) : Nat := (modelsFor (List.range k)).length

/-- Key of a corner query at position `p` on a cycle of length `k`. -/
def cornerKey (k p : Nat) : Nat := k * 8 + p

/-- Key of two chords `p q` and `p' q'` between positions below eight. -/
def crossKey (p q p' q' : Nat) : Nat := ((p * 8 + q) * 8 + p') * 8 + q'

/-- Two chords of a vertex link conflict when they share an end or alternate. -/
def Conflict (p q p' q' : Nat) : Prop :=
  p = p' ∨ p = q' ∨ q = p' ∨ q = q' ∨ PositionsAlternate p q p' q'

instance (p q p' q' : Nat) : Decidable (Conflict p q p' q') := by
  unfold Conflict
  infer_instance

end Ununfoldability.Vertex.Minima
