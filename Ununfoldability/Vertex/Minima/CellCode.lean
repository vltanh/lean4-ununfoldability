module

public import Ununfoldability.Vertex.Minima.CellCensusCertificate
public import Ununfoldability.Vertex.Minima.KeyMask

@[expose] public section

/-!
# List presentations of cell structures

A `Code` stores a cell structure by its number of vertices, its edges as pairs, and its faces as
lists of pairs. `Code.toComplex` forgets the order and the repetitions of these lists. Renaming,
edge deletion, and separations are computed on the lists, and each agrees with the corresponding
operation on finite sets. Two codes are compared through the bit masks of their edge keys. The
census certificates are checked by kernel reduction of these computations.
-/

namespace Ununfoldability.Vertex.Minima

theorem list_toFinset_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (l : List α) : (l.map f).toFinset = l.toFinset.image f := by
  ext x
  simp

namespace CellComplex

structure Code where
  vertices : Nat
  edges : List Pair
  faces : List (List Pair)
  deriving DecidableEq, Inhabited, Repr

def faceOf (f : List Pair) : Face := (f.map pair).toFinset

def Code.toComplex (c : Code) : Complex :=
  ⟨Finset.range c.vertices, (c.edges.map pair).toFinset, (c.faces.map faceOf).toFinset⟩

theorem Code.toComplex_default : (default : Code).toComplex = default := rfl

theorem Code.getD_map (l : List Code) (i : Nat) :
    (l.map Code.toComplex).getD i default = (l.getD i default).toComplex := by
  rw [← Code.toComplex_default, List.getD_map]

def Code.ofIncidence (g : Incidence) : Code :=
  ⟨g.vertices, g.edges, g.faces.map Incidence.boundaryEdges⟩

theorem Code.toComplex_ofIncidence (g : Incidence) :
    (Code.ofIncidence g).toComplex = CellComplex.ofIncidence g := by
  simp only [Code.toComplex, Code.ofIncidence, ofIncidence, List.map_map]
  rfl

/-! ## Ordered pairs -/

theorem pair_injective {e e' : Pair} (he : e.1 < e.2) (he' : e'.1 < e'.2)
    (h : pair e = pair e') : e = e' := by
  obtain ⟨a, b⟩ := e
  obtain ⟨a', b'⟩ := e'
  have h1 : a ∈ pair (a', b') := by rw [← h]; simp [pair]
  have h2 : b ∈ pair (a', b') := by rw [← h]; simp [pair]
  have h3 : a' ∈ pair (a, b) := by rw [h]; simp [pair]
  have h4 : b' ∈ pair (a, b) := by rw [h]; simp [pair]
  simp only [pair, Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3 h4
  simp only at he he'
  ext <;> simp only <;> omega

theorem pair_mem_toFinset {es : List Pair} {e : Pair} (hes : ∀ x ∈ es, x.1 < x.2)
    (he : e.1 < e.2) : pair e ∈ (es.map pair).toFinset ↔ e ∈ es := by
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨x, hx, hxe⟩
    rwa [← pair_injective (hes x hx) he hxe]
  · intro h
    exact ⟨e, h, rfl⟩

theorem mem_faceOf {f : List Pair} {E : Edge} : E ∈ faceOf f ↔ ∃ x ∈ f, pair x = E := by
  simp [faceOf]

theorem pair_orderedPair (a b : Nat) : pair (orderedPair a b) = ({a, b} : Edge) := by
  rcases le_total a b with h | h
  · simp [pair, orderedPair, min_eq_left h, max_eq_right h]
  · simp [pair, orderedPair, min_eq_right h, max_eq_left h, Finset.pair_comm]

/-! ## Renaming -/

def renamePair (q : Nat → Nat) (e : Pair) : Pair := orderedPair (q e.1) (q e.2)

theorem pair_renamePair (q : Nat → Nat) (e : Pair) :
    pair (renamePair q e) = renameEdge q (pair e) := by
  rw [renamePair, pair_orderedPair]
  simp [renameEdge, pair, Finset.image_insert]

def Code.rename (q : Nat → Nat) (c : Code) : Code :=
  ⟨c.vertices, c.edges.map (renamePair q), c.faces.map (List.map (renamePair q))⟩

theorem faceOf_rename (q : Nat → Nat) (f : List Pair) :
    faceOf (f.map (renamePair q)) = renameFace q (faceOf f) := by
  simp only [faceOf, renameFace, List.map_map]
  rw [show pair ∘ renamePair q = renameEdge q ∘ pair from funext (pair_renamePair q),
    ← List.map_map, list_toFinset_map]

theorem Code.toComplex_rename (q : Nat → Nat) (c : Code)
    (hq : (Finset.range c.vertices).image q = Finset.range c.vertices) :
    (c.rename q).toComplex = CellComplex.rename q c.toComplex := by
  apply Complex.ext
  · exact hq.symm
  · simp only [Code.toComplex, Code.rename, CellComplex.rename, List.map_map]
    rw [show pair ∘ renamePair q = renameEdge q ∘ pair from funext (pair_renamePair q),
      ← List.map_map, list_toFinset_map]
  · simp only [Code.toComplex, Code.rename, CellComplex.rename, List.map_map]
    rw [show faceOf ∘ List.map (renamePair q) = renameFace q ∘ faceOf from
      funext (faceOf_rename q), ← List.map_map, list_toFinset_map]

theorem image_range_of_perm {n : Nat} {p : List Nat} (hp : p.Perm (List.range n)) :
    (Finset.range n).image (fun v => p.getD v 0) = Finset.range n := by
  have hlen : p.length = n := by simpa using hp.length_eq
  have hmap : (List.range n).map (fun v => p.getD v 0) = p := by
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem p 0 h2
  have hrange : (List.range n).toFinset = Finset.range n := by
    ext
    simp
  rw [← hrange, ← list_toFinset_map, hmap, List.toFinset_eq_of_perm _ _ hp]

/-! ## Isomorphisms -/

/-- Every pair has its second label below sixteen. -/
def Code.small (c : Code) : Bool :=
  c.edges.all (fun e => Nat.blt e.2 16) && c.faces.all fun f => f.all fun e => Nat.blt e.2 16

def sameMembers (l l' : List Nat) : Bool := l.all (l'.contains ·) && l'.all (l.contains ·)

/-- Equal complexes, compared through the edge-key masks of the edges and faces. -/
def Code.sameComplex (c d : Code) : Bool :=
  Nat.beq c.vertices d.vertices && c.small && d.small &&
    Nat.beq (pairMask c.edges) (pairMask d.edges) &&
    sameMembers (c.faces.map pairMask) (d.faces.map pairMask)

theorem faceOf_eq_of_pairMask {f g : List Pair} (hf : ∀ e ∈ f, e.2 < 16) (hg : ∀ e ∈ g, e.2 < 16)
    (h : pairMask f = pairMask g) : faceOf f = faceOf g := by
  ext E
  simp only [mem_faceOf]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, (mem_iff_of_pairMask_eq hf hg h x).mp hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, (mem_iff_of_pairMask_eq hf hg h x).mpr hx, rfl⟩

theorem faces_subset_of_sameMembers {c d : List (List Pair)} (hc : ∀ f ∈ c, ∀ e ∈ f, e.2 < 16)
    (hd : ∀ f ∈ d, ∀ e ∈ f, e.2 < 16) (h : ∀ x ∈ c.map pairMask, x ∈ d.map pairMask) :
    ∀ F ∈ c.map faceOf, F ∈ d.map faceOf := by
  intro F hF
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hF
  obtain ⟨g, hg, hfg⟩ := List.mem_map.mp (h _ (List.mem_map.mpr ⟨f, hf, rfl⟩))
  exact List.mem_map.mpr ⟨g, hg, faceOf_eq_of_pairMask (hd g hg) (hc f hf) hfg⟩

theorem Code.sameComplex_sound {c d : Code} (h : c.sameComplex d = true) :
    c.toComplex = d.toComplex := by
  simp only [Code.sameComplex, Code.small, sameMembers, Bool.and_eq_true, Nat.beq_eq,
    List.all_eq_true, Nat.blt_eq, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨hv, ⟨hce, hcf⟩⟩, ⟨hde, hdf⟩⟩, he⟩, hf1, hf2⟩ := h
  apply Complex.ext
  · simp [Code.toComplex, hv]
  · ext E
    simp only [Code.toComplex, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, (mem_iff_of_pairMask_eq hce hde he x).mp hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, (mem_iff_of_pairMask_eq hce hde he x).mpr hx, rfl⟩
  · ext F
    simp only [Code.toComplex, List.mem_toFinset]
    exact ⟨faces_subset_of_sameMembers hcf hdf hf1 F,
      faces_subset_of_sameMembers hdf hcf hf2 F⟩


def Code.bounded (c : Code) : Bool :=
  c.edges.all (fun e => Nat.blt e.1 c.vertices && Nat.blt e.2 c.vertices) &&
    c.faces.all fun f => f.all fun e => Nat.blt e.1 c.vertices && Nat.blt e.2 c.vertices

theorem pair_subset_range {e : Pair} {n : Nat} (h : e.1 < n ∧ e.2 < n) :
    pair e ⊆ Finset.range n := by
  intro v hv
  simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact Finset.mem_range.mpr h.1
  · exact Finset.mem_range.mpr h.2

theorem Code.bounded_sound {c : Code} (h : c.bounded = true) : Bounded c.toComplex := by
  simp only [Code.bounded, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h
  refine ⟨?_, ?_⟩
  · intro E hE
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hE)
    exact pair_subset_range (h.1 e he)
  · intro F hF E hE
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hF)
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hE)
    exact pair_subset_range (h.2 f hf e he)

/-- Entry `v` of a packed list of labels below sixteen. -/
def nibble (P v : Nat) : Nat := (P >>> (4 * v)) &&& 15

def packLabels : List Nat → Nat
  | [] => 0
  | x :: xs => x ||| (packLabels xs <<< 4)

theorem testBit_packLabels :
    ∀ (l : List Nat), (∀ x ∈ l, x < 16) → ∀ i, (packLabels l).testBit i =
      (l.getD (i / 4) 0).testBit (i % 4)
  | [], _, i => by simp [packLabels]
  | x :: xs, h, i => by
    have hx : x < 16 := h x List.mem_cons_self
    rw [packLabels, Nat.testBit_or, Nat.testBit_shiftLeft,
      testBit_packLabels xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    by_cases hi : i < 4
    · have h1 : i / 4 = 0 := Nat.div_eq_of_lt hi
      have h2 : i % 4 = i := Nat.mod_eq_of_lt hi
      simp [h1, h2, show ¬(i ≥ 4) by omega]
    · have h1 : i / 4 = (i - 4) / 4 + 1 := by omega
      have h2 : i % 4 = (i - 4) % 4 := by omega
      have hx' : x.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (n := 2) (by decide)
          (show 4 ≤ i by omega)))
      simp [h1, h2, hx', show i ≥ 4 by omega]

theorem nibble_packLabels {l : List Nat} (h : ∀ x ∈ l, x < 16) (v : Nat) :
    nibble (packLabels l) v = l.getD v 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  unfold nibble
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_packLabels l h]
  by_cases hi : i < 4
  · have : 15 = 2 ^ 4 - 1 := rfl
    rw [this, Nat.testBit_two_pow_sub_one]
    simp only [hi, decide_true, Bool.and_true]
    congr 2 <;> omega
  · have : 15 = 2 ^ 4 - 1 := rfl
    rw [this, Nat.testBit_two_pow_sub_one]
    simp only [hi, decide_false, Bool.and_false]
    have hv : l.getD v 0 < 2 ^ 4 := by
      rw [List.getD_eq_getElem?_getD]
      cases hl : l[v]? with
      | none => simp
      | some x => exact h x (List.mem_of_getElem? hl)
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv
      (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-- `pairKey (orderedPair a b)` without building the pair. -/
def okey (a b : Nat) : Nat := bif Nat.blt b a then b * 16 + a else a * 16 + b

theorem okey_eq (a b : Nat) : okey a b = pairKey (orderedPair a b) := by
  unfold okey pairKey orderedPair
  by_cases h : b < a
  · simp [h, Nat.min_eq_right (Nat.le_of_lt h), Nat.max_eq_left (Nat.le_of_lt h)]
  · simp [h, Nat.min_eq_left (Nat.not_lt.mp h), Nat.max_eq_right (Nat.not_lt.mp h)]

/-- Keys of the pairs renamed by the packed labels `P`. -/
def renamedKeys (P : Nat) (l : List Pair) : Nat :=
  keyMask (l.map fun e => okey (nibble P e.1) (nibble P e.2))

theorem renamedKeys_eq {P : Nat} {q : Nat → Nat} {l : List Pair}
    (hq : ∀ e ∈ l, nibble P e.1 = q e.1 ∧ nibble P e.2 = q e.2) :
    renamedKeys P l = pairMask (l.map (renamePair q)) := by
  unfold renamedKeys pairMask
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro e he
  simp only [Function.comp, renamePair, ← okey_eq, (hq e he).1, (hq e he).2]

def Code.isoCore (n : Nat) (c d : Code) (p : List Nat) : Bool :=
  let P := packLabels p
  Nat.beq c.vertices n && Nat.beq d.vertices n && Nat.ble n 16 && Nat.beq p.length n &&
    nodupBelow n 0 p && d.small &&
    Nat.beq (renamedKeys P c.edges) (pairMask d.edges) &&
    sameMembers (c.faces.map (renamedKeys P)) (d.faces.map pairMask)

def Code.isoCheck (n : Nat) (c d : Code) (p : List Nat) : Bool :=
  Code.isoCore n c d p && c.bounded

theorem Code.isoCore_sound {n : Nat} {c d : Code} {p : List Nat} (hb : c.bounded = true)
    (h : Code.isoCore n c d p = true) :
    ListIsomorphism n c.toComplex d.toComplex p := by
  simp only [Code.isoCore, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hc, hd⟩, hn⟩, hl⟩, hnd⟩, hds⟩, he⟩, hf⟩ := h
  have hp := perm_of_nodupBelow hnd hl
  have hlt := (nodupBelow_sound n p 0 hnd).2.1
  have hp16 : ∀ x ∈ p, x < 16 := fun x hx => Nat.lt_of_lt_of_le (hlt x hx) hn
  set q : Nat → Nat := fun v => p.getD v 0 with hqdef
  have hqv : ∀ v, nibble (packLabels p) v = q v := nibble_packLabels hp16
  have hq16 : ∀ v, q v < 16 := by
    intro v
    simp only [hqdef, List.getD_eq_getElem?_getD]
    cases hv : p[v]? with
    | none => simp
    | some x => exact hp16 x (List.mem_of_getElem? hv)
  have hsame : (c.rename q).sameComplex d = true := by
    have hedges := renamedKeys_eq (l := c.edges) (fun e _ => ⟨hqv e.1, hqv e.2⟩)
    have hfaces : c.faces.map (renamedKeys (packLabels p)) =
        (c.faces.map (List.map (renamePair q))).map pairMask := by
      rw [List.map_map]
      apply List.map_congr_left
      intro f _
      exact renamedKeys_eq fun e _ => ⟨hqv e.1, hqv e.2⟩
    have hsmall : (c.rename q).small = true := by
      simp only [Code.small, Code.rename, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq]
      refine ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
        unfold renamePair orderedPair
        exact Nat.max_lt.mpr ⟨hq16 _, hq16 _⟩
      · intro f hf x hx
        obtain ⟨f', _, rfl⟩ := List.mem_map.mp hf
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
        unfold renamePair orderedPair
        exact Nat.max_lt.mpr ⟨hq16 _, hq16 _⟩
    simp only [Code.sameComplex, Bool.and_eq_true, Nat.beq_eq]
    refine ⟨⟨⟨⟨by simp [Code.rename, hc, hd], hsmall⟩, hds⟩, ?_⟩, ?_⟩
    · rw [← he, hedges]
      rfl
    · rw [show (c.rename q).faces = c.faces.map (List.map (renamePair q)) from rfl, ← hfaces]
      exact hf
  refine ⟨by simp [Code.toComplex, hc], by simp [Code.toComplex, hd], hp,
    Code.bounded_sound hb, ?_⟩
  have hqr : (Finset.range c.vertices).image q = Finset.range c.vertices := by
    rw [hc]
    exact image_range_of_perm hp
  rw [← Code.toComplex_rename _ _ hqr, Code.sameComplex_sound hsame]

theorem Code.isoCheck_sound {n : Nat} {c d : Code} {p : List Nat}
    (h : Code.isoCheck n c d p = true) : ListIsomorphism n c.toComplex d.toComplex p := by
  simp only [Code.isoCheck, Bool.and_eq_true] at h
  exact Code.isoCore_sound h.2 h.1

/-! ## Indexed tables -/

/-- Element `i` of the concatenation of `blocks`, read from block `i / size`. -/
def blockGet {α : Type} [Inhabited α] (blocks : List (List α)) (size i : Nat) : α :=
  (blocks.getD (i / size) []).getD (i % size) default

theorem blockGet_eq {α : Type} [Inhabited α] {blocks : List (List α)} {size : Nat}
    (hsize : 0 < size)
    (hle : ∀ b ∈ blocks, b.length ≤ size) (hfull : ∀ b ∈ blocks.dropLast, b.length = size)
    (i : Nat) : blockGet blocks size i = blocks.flatten.getD i default := by
  induction blocks generalizing i with
  | nil => simp [blockGet]
  | cons b bs ih =>
    have hb : b.length ≤ size := hle b List.mem_cons_self
    have hle' : ∀ x ∈ bs, x.length ≤ size := fun x hx => hle x (List.mem_cons_of_mem _ hx)
    have hfull' : ∀ x ∈ bs.dropLast, x.length = size := by
      intro x hx
      cases bs with
      | nil => simp at hx
      | cons y ys => exact hfull x (by simp [List.dropLast_cons_cons, hx])
    rcases Nat.lt_or_ge i size with hi | hi
    · have hdiv : i / size = 0 := Nat.div_eq_of_lt hi
      have hmod : i % size = i := Nat.mod_eq_of_lt hi
      simp only [blockGet, hdiv, hmod, List.getD_cons_zero, List.flatten_cons]
      by_cases hib : i < b.length
      · rw [List.getD_append _ _ _ _ hib]
      · have hbs : bs = [] := by
          cases bs with
          | nil => rfl
          | cons y ys =>
            have := hfull b (by simp [List.dropLast_cons_cons])
            omega
        subst hbs
        simp only [List.flatten_nil, List.append_nil]
    · have hdiv : i / size = (i - size) / size + 1 := Nat.div_eq_sub_div hsize hi
      have hmod : i % size = (i - size) % size := Nat.mod_eq_sub_mod hi
      cases bs with
      | nil =>
        simp only [blockGet, hdiv, List.getD_cons_succ, List.getD_nil, List.flatten_cons,
          List.flatten_nil, List.append_nil]
        rw [List.getD_eq_default _ _ (by omega)]
      | cons y ys =>
        have hbsize : b.length = size := hfull b (by simp [List.dropLast_cons_cons])
        have h := ih hle' hfull' (i - size)
        simp only [blockGet] at h ⊢
        rw [hdiv, hmod, List.getD_cons_succ, h]
        conv_rhs => rw [List.flatten_cons]
        rw [List.getD_append_right _ _ _ _ (by omega), hbsize]

def attachCheck (sget : Nat → Code) (scount : Nat) (tget : Nat → Code) (tcount : Nat)
    (a : Attachment) : Bool :=
  a.1 < scount && a.2.1 < tcount &&
    Code.isoCheck (sget a.1).vertices (sget a.1) (tget a.2.1) a.2.2

theorem attachCheck_sound {source target : List Code} {sget tget : Nat → Code}
    {scount tcount : Nat} (hs : ∀ i, sget i = source.getD i default)
    (hsc : source.length = scount) (ht : ∀ i, tget i = target.getD i default)
    (htc : target.length = tcount) {a : Attachment}
    (h : attachCheck sget scount tget tcount a = true) :
    AttachmentValid (source.map Code.toComplex) (target.map Code.toComplex) a := by
  simp only [attachCheck, Bool.and_eq_true, decide_eq_true_eq, hs, ht] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨by simpa [hsc] using h1, by simpa [htc] using h2, ?_⟩
  rw [Code.getD_map, Code.getD_map]
  simpa [Code.toComplex] using Code.isoCheck_sound h3

/-! ## Deletion and separations -/

def Code.Canonical (c : Code) : Prop :=
  (∀ x ∈ c.edges, x.1 < x.2) ∧ ∀ f ∈ c.faces, ∀ x ∈ f, x.1 < x.2

def Code.canonical (c : Code) : Bool :=
  c.edges.all (fun x => x.1 < x.2) && c.faces.all fun f => f.all fun x => x.1 < x.2

theorem Code.canonical_sound {c : Code} (h : c.canonical = true) : c.Canonical := by
  simpa [Code.canonical, Code.Canonical] using h

/-- `x != e` for pairs, by comparisons of labels. -/
def pairNe (x e : Pair) : Bool := !(Nat.beq x.1 e.1 && Nat.beq x.2 e.2)

/-- `f.contains e` for lists of pairs, by comparisons of labels. -/
def hasPair (f : List Pair) (e : Pair) : Bool := f.any fun x => Nat.beq x.1 e.1 && Nat.beq x.2 e.2

theorem pairEq_iff (x e : Pair) : (Nat.beq x.1 e.1 && Nat.beq x.2 e.2) = true ↔ x = e := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := e
  simp [Prod.ext_iff]

theorem pairNe_eq (x e : Pair) : pairNe x e = (x != e) := by
  apply Bool.eq_iff_iff.mpr
  simp only [pairNe, Bool.not_eq_true', bne_iff_ne, ne_eq]
  rw [← pairEq_iff]
  cases (Nat.beq x.1 e.1 && Nat.beq x.2 e.2) <;> simp

theorem hasPair_eq (f : List Pair) (e : Pair) : hasPair f e = f.contains e := by
  apply Bool.eq_iff_iff.mpr
  simp only [hasPair, List.any_eq_true, pairEq_iff, List.contains_iff_mem]
  exact ⟨fun ⟨x, hx, hxe⟩ => hxe ▸ hx, fun h => ⟨e, h, rfl⟩⟩

def Code.delete (c : Code) (e : Pair) : Code :=
  ⟨c.vertices, c.edges.filter (pairNe · e),
    ((c.faces.filter (hasPair · e)).flatten.filter (pairNe · e)) ::
      c.faces.filter fun f => !hasPair f e⟩

theorem Code.delete_eq (c : Code) (e : Pair) : c.delete e =
    ⟨c.vertices, c.edges.filter (· != e),
      ((c.faces.filter (·.contains e)).flatten.filter (· != e)) ::
        c.faces.filter fun f => !f.contains e⟩ := by
  simp only [Code.delete, pairNe_eq, hasPair_eq]

theorem Code.bounded_delete {c : Code} (e : Pair) (h : c.bounded = true) :
    (c.delete e).bounded = true := by
  simp only [Code.bounded, Code.delete, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h ⊢
  refine ⟨fun x hx => h.1 x (List.mem_filter.mp hx).1, ?_⟩
  intro f hf x hx
  rcases List.mem_cons.mp hf with rfl | hf
  · obtain ⟨g, hg, hxg⟩ := List.mem_flatten.mp (List.mem_filter.mp hx).1
    exact h.2 g (List.mem_filter.mp hg).1 x hxg
  · exact h.2 f (List.mem_filter.mp hf).1 x hx

theorem Code.toComplex_delete {c : Code} {e : Pair} (hc : c.Canonical) (he : e.1 < e.2) :
    (c.delete e).toComplex = CellComplex.delete c.toComplex (pair e) := by
  rw [Code.delete_eq]
  have hface : ∀ f ∈ c.faces, (pair e ∈ faceOf f ↔ e ∈ f) := fun f hf =>
    pair_mem_toFinset (hc.2 f hf) he
  apply Complex.ext
  · rfl
  · ext E
    simp only [Code.toComplex, CellComplex.delete, Finset.mem_erase, List.mem_toFinset,
      List.mem_map, List.mem_filter, bne_iff_ne, ne_eq]
    constructor
    · rintro ⟨x, ⟨hx, hxe⟩, rfl⟩
      exact ⟨fun h => hxe (pair_injective (hc.1 x hx) he h), x, hx, rfl⟩
    · rintro ⟨hE, x, hx, rfl⟩
      exact ⟨x, ⟨hx, fun h => hE (h ▸ rfl)⟩, rfl⟩
  · simp only [Code.toComplex, CellComplex.delete, List.map_cons, List.toFinset_cons]
    congr 1
    · ext E
      constructor
      · intro hE
        obtain ⟨x, hx, rfl⟩ := mem_faceOf.mp hE
        simp only [List.mem_filter, List.mem_flatten, bne_iff_ne, ne_eq] at hx
        obtain ⟨⟨f, hf, hxf⟩, hxe⟩ := hx
        simp only [List.contains_iff_mem] at hf
        refine Finset.mem_erase.mpr ⟨fun h => hxe (pair_injective (hc.2 f hf.1 x hxf) he h), ?_⟩
        refine Finset.mem_biUnion.mpr ⟨faceOf f, ?_, mem_faceOf.mpr ⟨x, hxf, rfl⟩⟩
        exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨f, hf.1, rfl⟩),
          (hface f hf.1).mpr hf.2⟩
      · intro hE
        obtain ⟨hEe, hE⟩ := Finset.mem_erase.mp hE
        obtain ⟨F, hF, hEF⟩ := Finset.mem_biUnion.mp hE
        obtain ⟨hF, heF⟩ := Finset.mem_filter.mp hF
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hF)
        obtain ⟨x, hxf, rfl⟩ := mem_faceOf.mp hEF
        refine mem_faceOf.mpr ⟨x, ?_, rfl⟩
        simp only [List.mem_filter, List.mem_flatten, bne_iff_ne, ne_eq, List.contains_iff_mem]
        exact ⟨⟨f, ⟨hf, (hface f hf).mp heF⟩, hxf⟩, fun h => hEe (h ▸ rfl)⟩
    · ext F
      simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter]
      constructor
      · rintro ⟨f, ⟨hf, hef⟩, rfl⟩
        refine ⟨⟨f, hf, rfl⟩, fun h => ?_⟩
        have hmem := (hface f hf).mp h
        simp [hmem] at hef
      · rintro ⟨⟨f, hf, rfl⟩, hef⟩
        refine ⟨f, ⟨hf, ?_⟩, rfl⟩
        have hmem : e ∉ f := fun h => hef ((hface f hf).mpr h)
        simpa using hmem

def Code.separationCheck (c : Code) (removed left : List Nat) : Bool :=
  let right := (List.range c.vertices).filter fun v => !removed.contains v && !left.contains v
  decide (removed.length ≤ 2) && !left.isEmpty &&
    left.all (fun v => v < c.vertices && !removed.contains v) && !right.isEmpty &&
    left.all fun u => right.all fun v => !c.edges.contains (orderedPair u v)

/-- `separationCheck`, reading the edges from the key mask `em`. -/
def Code.separationMask (c : Code) (em : Nat) (removed left : List Nat) : Bool :=
  let right := (List.range c.vertices).filter fun v => !removed.contains v && !left.contains v
  Nat.ble c.vertices 16 && decide (removed.length ≤ 2) && !left.isEmpty &&
    left.all (fun v => v < c.vertices && !removed.contains v) && !right.isEmpty &&
    left.all fun u => right.all fun v => !em.testBit (pairKey (orderedPair u v))

theorem Code.separationCheck_of_mask {c : Code} {em : Nat} {removed left : List Nat}
    (hem : ∀ x : Pair, x.2 < 16 → (em.testBit (pairKey x) = true ↔ x ∈ c.edges))
    (h : c.separationMask em removed left = true) : c.separationCheck removed left = true := by
  simp only [Code.separationMask, Code.separationCheck, Bool.and_eq_true, Nat.ble_eq,
    List.all_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, fun u hu v hv => ?_⟩
  have huv := h5 u hu v hv
  have hu' : u < c.vertices := by
    have := h3 u hu
    simp only [decide_eq_true_eq] at this
    exact this.1
  have hv' : v < c.vertices := List.mem_range.mp (List.mem_filter.mp hv).1
  have h16 : (orderedPair u v).2 < 16 := by
    unfold orderedPair
    exact Nat.lt_of_lt_of_le (Nat.max_lt.mpr ⟨hu', hv'⟩) h0
  rw [Bool.not_eq_true', ← Bool.not_eq_true] at huv ⊢
  rw [List.contains_iff_mem]
  exact fun hm => huv ((hem _ h16).mpr hm)

theorem Code.separationCheck_sound {c : Code} {removed left : List Nat}
    (hc : ∀ x ∈ c.edges, x.1 < x.2) (h : c.separationCheck removed left = true) :
    Separation c.toComplex removed.toFinset left.toFinset := by
  simp only [Code.separationCheck, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hright : ∀ v ∈ SDiff.sdiff (SDiff.sdiff c.toComplex.vertices removed.toFinset)
      left.toFinset, v ∈ (List.range c.vertices).filter
        fun v => !removed.contains v && !left.contains v := by
    intro v hv
    simp only [Code.toComplex, Finset.mem_sdiff, Finset.mem_range, List.mem_toFinset] at hv
    simp [hv.1.1, hv.1.2, hv.2]
  refine ⟨(List.toFinset_card_le removed).trans h1, ?_, ?_, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil left h2
    exact ⟨u, List.mem_toFinset.mpr hu⟩
  · intro v hv
    have hv := h3 v (List.mem_toFinset.mp hv)
    simp only [Code.toComplex, Finset.mem_sdiff, Finset.mem_range, List.mem_toFinset]
    simpa using hv
  · obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ h4
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true'] at hv
    refine ⟨v, ?_⟩
    simp only [Code.toComplex, Finset.mem_sdiff, Finset.mem_range, List.mem_toFinset]
    refine ⟨⟨hv.1, fun hr => ?_⟩, fun hl => ?_⟩
    · simp [hr] at hv
    · simp [hl] at hv
  · intro u hu v hv hE
    have hvr := hright v hv
    have hul := List.mem_toFinset.mp hu
    have huv : u ≠ v := by
      rintro rfl
      simp only [Code.toComplex, Finset.mem_sdiff] at hv
      exact hv.2 hu
    have hcheck := h5 u hul v hvr
    obtain ⟨x, hx, hxe⟩ := List.mem_map.mp (List.mem_toFinset.mp hE)
    have hord : (orderedPair u v).1 < (orderedPair u v).2 := by
      simp only [orderedPair]
      omega
    have hx' : x = orderedPair u v :=
      pair_injective (hc x hx) hord (hxe.trans (pair_orderedPair u v).symm)
    subst hx'
    simp [hx] at hcheck

/-! ## Deletion witnesses -/

inductive CodeWitness where
  | target (index : Nat) (permutation : List Nat)
  | blocked (removed left : List Nat)
  deriving DecidableEq, Inhabited

abbrev CodeMove := Pair × CodeWitness

def CodeWitness.toWitness : CodeWitness → DeletionWitness
  | .target i p => .target i p
  | .blocked removed left => .blocked removed.toFinset left.toFinset

def CodeMove.toMove (m : CodeMove) : Move := (pair m.1, m.2.toWitness)

def moveCheck (get : Nat → Code) (count : Nat) (c : Code) (em : Nat) (m : CodeMove) : Bool :=
  decide (m.1.1 < m.1.2) && Nat.blt m.1.2 16 &&
    match m.2 with
    | .target i p => i < count && Code.isoCore c.vertices (c.delete m.1) (get i) p
    | .blocked removed left =>
        (c.delete m.1).separationMask (diff em (1 <<< pairKey m.1)) removed left

/-- One move for each edge, in the order of the edges. -/
def movesFrom (get : Nat → Code) (count : Nat) (c : Code) (em : Nat) :
    List Pair → List CodeMove → Bool
  | [], _ => true
  | _ :: _, [] => false
  | e :: es, m :: ms => Nat.beq m.1.1 e.1 && Nat.beq m.1.2 e.2 && moveCheck get count c em m &&
      movesFrom get count c em es ms

theorem movesFrom_sound {get : Nat → Code} {count : Nat} {c : Code} {em : Nat} :
    ∀ (es : List Pair) (moves : List CodeMove), movesFrom get count c em es moves = true →
      ∀ e ∈ es, ∃ m ∈ moves, m.1 = e ∧ moveCheck get count c em m = true
  | [], _, _, e, he => by simp at he
  | _ :: _, [], h, _, _ => by simp [movesFrom] at h
  | x :: es, m :: ms, h, e, he => by
    simp only [movesFrom, Bool.and_eq_true] at h
    obtain ⟨⟨hm, hcheck⟩, hrest⟩ := h
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨m, List.mem_cons_self, (pairEq_iff m.1 e).mp (by simpa using hm), hcheck⟩
    · obtain ⟨m', hm', h1, h2⟩ := movesFrom_sound es ms hrest e he
      exact ⟨m', List.mem_cons_of_mem _ hm', h1, h2⟩

def movesCheck (get : Nat → Code) (count : Nat) (c : Code) (moves : List CodeMove) : Bool :=
  c.canonical && c.bounded && c.small && movesFrom get count c (pairMask c.edges) c.edges moves

theorem movesCheck_sound {maps : List Code} {get : Nat → Code} {count : Nat}
    (hget : ∀ i, get i = maps.getD i default) (hcount : maps.length = count)
    {c : Code} {moves : List CodeMove} (h : movesCheck get count c moves = true) :
    MovesComplete (maps.map Code.toComplex) c.toComplex (moves.map CodeMove.toMove) := by
  simp only [movesCheck, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hcan, hb⟩, hsmall⟩, hall⟩ := h
  have hc := Code.canonical_sound hcan
  have hes : ∀ q ∈ c.edges, q.2 < 16 := by
    simp only [Code.small, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsmall
    exact hsmall.1
  intro E hE
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hE)
  obtain ⟨m, hm, hme, hvalid⟩ := movesFrom_sound c.edges moves hall e he
  refine ⟨m.toMove, List.mem_map.mpr ⟨m, hm, rfl⟩, by simp [CodeMove.toMove, hme], ?_⟩
  obtain ⟨e', w⟩ := m
  simp only at hme
  subst hme
  simp only [moveCheck, Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq] at hvalid
  obtain ⟨⟨hord, he16⟩, hw⟩ := hvalid
  cases w with
  | target i p =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, hget] at hw
    obtain ⟨hi, hiso⟩ := hw
    simp only [MoveValid, CodeMove.toMove, CodeWitness.toWitness]
    refine ⟨by simpa [hcount] using hi, ?_⟩
    rw [Code.getD_map, ← Code.toComplex_delete hc hord]
    simpa [Code.toComplex] using Code.isoCore_sound (Code.bounded_delete e' hb) hiso
  | blocked removed left =>
    simp only [MoveValid, CodeMove.toMove, CodeWitness.toWitness]
    rw [← Code.toComplex_delete hc hord]
    have hem : ∀ x : Pair, x.2 < 16 →
        ((diff (pairMask c.edges) (1 <<< pairKey e')).testBit (pairKey x) = true ↔
          x ∈ (c.delete e').edges) := by
      intro x hx
      rw [testBit_diff, Bool.and_eq_true, ← mem_iff_pairMask hes hx, Nat.one_shiftLeft,
        Nat.testBit_two_pow, Bool.not_eq_true', decide_eq_false_iff_not]
      simp only [Code.delete, List.mem_filter, pairNe_eq, bne_iff_ne, ne_eq]
      exact and_congr_right fun _ => ⟨fun h hxe => h (hxe ▸ rfl),
        fun h hk => h (pairKey_inj hx he16 hk.symm)⟩
    exact Code.separationCheck_sound (fun x hx => hc.1 x (List.mem_filter.mp hx).1)
      (Code.separationCheck_of_mask hem hw)

end CellComplex

end Ununfoldability.Vertex.Minima
