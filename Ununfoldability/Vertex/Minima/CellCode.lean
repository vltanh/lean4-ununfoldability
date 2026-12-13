module

public import Ununfoldability.Vertex.Minima.CellCensusCertificate

@[expose] public section

/-!
# List presentations of cell structures

A `Code` stores a cell structure by its number of vertices, its edges as pairs, and its faces as
lists of pairs. `Code.toComplex` forgets the order and the repetitions of these lists. Renaming,
sorting, edge deletion, and separations are computed on the lists, and each agrees with the
corresponding operation on finite sets. The census certificates are checked by kernel reduction
of these list computations.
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

/-! ## Sorting -/

def pairLE (a b : Pair) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)

def faceLE : List Pair → List Pair → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then faceLE as bs else pairLE a b

/-- Insertion into a list sorted by `le`. -/
def insertBy {α : Type} (le : α → α → Bool) (a : α) : List α → List α
  | [] => [a]
  | b :: bs => if le a b then a :: b :: bs else b :: insertBy le a bs

def sortBy {α : Type} (le : α → α → Bool) : List α → List α
  | [] => []
  | a :: as => insertBy le a (sortBy le as)

theorem perm_insertBy {α : Type} (le : α → α → Bool) (a : α) (l : List α) :
    (insertBy le a l).Perm (a :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons b bs ih =>
    simp only [insertBy]
    split
    · exact List.Perm.refl _
    · exact (ih.cons b).trans (List.Perm.swap a b bs)

theorem perm_sortBy {α : Type} (le : α → α → Bool) (l : List α) : (sortBy le l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a as ih => exact (perm_insertBy le a _).trans (ih.cons a)

def sortPairs (l : List Pair) : List Pair := sortBy pairLE l

def Code.normalize (c : Code) : Code :=
  ⟨c.vertices, sortPairs c.edges, sortBy faceLE (c.faces.map sortPairs)⟩

theorem faceOf_sortPairs (f : List Pair) : faceOf (sortPairs f) = faceOf f :=
  List.toFinset_eq_of_perm _ _ ((perm_sortBy _ _).map _)

theorem Code.toComplex_normalize (c : Code) : c.normalize.toComplex = c.toComplex := by
  apply Complex.ext
  · rfl
  · exact List.toFinset_eq_of_perm _ _ ((perm_sortBy _ _).map _)
  · simp only [Code.toComplex, Code.normalize]
    rw [List.toFinset_eq_of_perm _ _ ((perm_sortBy _ _).map faceOf), List.map_map]
    exact congrArg List.toFinset (List.map_congr_left fun f _ => faceOf_sortPairs f)

/-! ## Isomorphisms -/

def Code.bounded (c : Code) : Bool :=
  c.edges.all (fun e => e.1 < c.vertices && e.2 < c.vertices) &&
    c.faces.all fun f => f.all fun e => e.1 < c.vertices && e.2 < c.vertices

theorem pair_subset_range {e : Pair} {n : Nat} (h : e.1 < n ∧ e.2 < n) :
    pair e ⊆ Finset.range n := by
  intro v hv
  simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact Finset.mem_range.mpr h.1
  · exact Finset.mem_range.mpr h.2

theorem Code.bounded_sound {c : Code} (h : c.bounded = true) : Bounded c.toComplex := by
  simp only [Code.bounded, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, ?_⟩
  · intro E hE
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hE)
    exact pair_subset_range (h.1 e he)
  · intro F hF E hE
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hF)
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hE)
    exact pair_subset_range (h.2 f hf e he)

def Code.isoCheck (n : Nat) (c d : Code) (p : List Nat) : Bool :=
  c.vertices == n && d.vertices == n && decide (p.Perm (List.range n)) && c.bounded &&
    (c.rename fun v => p.getD v 0).normalize == d.normalize

theorem Code.isoCheck_sound {n : Nat} {c d : Code} {p : List Nat}
    (h : Code.isoCheck n c d p = true) :
    ListIsomorphism n c.toComplex d.toComplex p := by
  simp only [Code.isoCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hc, hd⟩, hp⟩, hb⟩, heq⟩ := h
  refine ⟨by simp [Code.toComplex, hc], by simp [Code.toComplex, hd], hp,
    Code.bounded_sound hb, ?_⟩
  have hq : (Finset.range c.vertices).image (fun v => p.getD v 0) =
      Finset.range c.vertices := by
    rw [hc]
    exact image_range_of_perm hp
  rw [← Code.toComplex_rename _ _ hq, ← Code.toComplex_normalize, heq,
    Code.toComplex_normalize]

/-! ## Indexed tables -/

/-- Element `i` of the concatenation of `blocks`, read from block `i / size`. -/
def blockGet (blocks : List (List Code)) (size i : Nat) : Code :=
  (blocks.getD (i / size) []).getD (i % size) default

theorem blockGet_eq {blocks : List (List Code)} {size : Nat} (hsize : 0 < size)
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

def Code.delete (c : Code) (e : Pair) : Code :=
  ⟨c.vertices, c.edges.filter (· != e),
    ((c.faces.filter (·.contains e)).flatten.filter (· != e)) ::
      c.faces.filter fun f => !f.contains e⟩

theorem Code.toComplex_delete {c : Code} {e : Pair} (hc : c.Canonical) (he : e.1 < e.2) :
    (c.delete e).toComplex = CellComplex.delete c.toComplex (pair e) := by
  have hface : ∀ f ∈ c.faces, (pair e ∈ faceOf f ↔ e ∈ f) := fun f hf =>
    pair_mem_toFinset (hc.2 f hf) he
  apply Complex.ext
  · rfl
  · ext E
    simp only [Code.toComplex, Code.delete, CellComplex.delete, Finset.mem_erase, List.mem_toFinset,
      List.mem_map, List.mem_filter, bne_iff_ne, ne_eq]
    constructor
    · rintro ⟨x, ⟨hx, hxe⟩, rfl⟩
      exact ⟨fun h => hxe (pair_injective (hc.1 x hx) he h), x, hx, rfl⟩
    · rintro ⟨hE, x, hx, rfl⟩
      exact ⟨x, ⟨hx, fun h => hE (h ▸ rfl)⟩, rfl⟩
  · simp only [Code.toComplex, Code.delete, CellComplex.delete, List.map_cons, List.toFinset_cons]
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

def moveCheck (get : Nat → Code) (count : Nat) (c : Code) (m : CodeMove) : Bool :=
  decide (m.1.1 < m.1.2) &&
    match m.2 with
    | .target i p => i < count && Code.isoCheck c.vertices (c.delete m.1) (get i) p
    | .blocked removed left => (c.delete m.1).separationCheck removed left

def movesCheck (get : Nat → Code) (count : Nat) (c : Code) (moves : List CodeMove) : Bool :=
  c.canonical && c.edges.all fun e => moves.any fun m => m.1 == e && moveCheck get count c m

theorem movesCheck_sound {maps : List Code} {get : Nat → Code} {count : Nat}
    (hget : ∀ i, get i = maps.getD i default) (hcount : maps.length = count)
    {c : Code} {moves : List CodeMove} (h : movesCheck get count c moves = true) :
    MovesComplete (maps.map Code.toComplex) c.toComplex (moves.map CodeMove.toMove) := by
  simp only [movesCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    beq_iff_eq] at h
  obtain ⟨hcan, hall⟩ := h
  have hc := Code.canonical_sound hcan
  intro E hE
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hE)
  obtain ⟨m, hm, hme, hvalid⟩ := hall e he
  refine ⟨m.toMove, List.mem_map.mpr ⟨m, hm, rfl⟩, by simp [CodeMove.toMove, hme], ?_⟩
  obtain ⟨e', w⟩ := m
  simp only at hme
  subst hme
  simp only [moveCheck, Bool.and_eq_true, decide_eq_true_eq] at hvalid
  obtain ⟨hord, hw⟩ := hvalid
  cases w with
  | target i p =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, hget] at hw
    obtain ⟨hi, hiso⟩ := hw
    simp only [MoveValid, CodeMove.toMove, CodeWitness.toWitness]
    refine ⟨by simpa [hcount] using hi, ?_⟩
    rw [Code.getD_map, ← Code.toComplex_delete hc hord]
    simpa [Code.toComplex] using Code.isoCheck_sound hiso
  | blocked removed left =>
    simp only [MoveValid, CodeMove.toMove, CodeWitness.toWitness]
    rw [← Code.toComplex_delete hc hord]
    exact Code.separationCheck_sound (fun x hx => hc.1 x (List.mem_filter.mp hx).1) hw

end CellComplex

end Ununfoldability.Vertex.Minima
