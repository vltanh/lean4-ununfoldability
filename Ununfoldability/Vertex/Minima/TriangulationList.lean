module

public import Ununfoldability.Vertex.Minima.TriangulationCertificate
public import Ununfoldability.Vertex.Minima.KeyMask

@[expose] public section

/-!
# List replay of the normalized-star search

`checkL` runs the boundary-extension search of `check` on lists of sorted vertex triples.
Edge counts, neighbor counts, admissibility, and insertion are computed on the lists, and each
agrees with the corresponding finite-set operation. A successful list replay therefore proves
the finite-set search.
-/

namespace Ununfoldability.Vertex.Minima.TriangulationSearch

abbrev Tri := Nat × Nat × Nat

def Tri.toFinset (t : Tri) : Triangle := {t.1, t.2.1, t.2.2}

def Tri.Sorted (t : Tri) : Prop := t.1 < t.2.1 ∧ t.2.1 < t.2.2

instance (t : Tri) : Decidable t.Sorted := by
  unfold Tri.Sorted
  infer_instance

def Tri.mem (v : Nat) (t : Tri) : Bool := v == t.1 || v == t.2.1 || v == t.2.2

theorem Tri.mem_iff {v : Nat} {t : Tri} : t.mem v = true ↔ v ∈ t.toFinset := by
  simp [Tri.mem, Tri.toFinset, or_assoc]

theorem Tri.toFinset_injective {s t : Tri} (hs : s.Sorted) (ht : t.Sorted)
    (h : s.toFinset = t.toFinset) : s = t := by
  obtain ⟨a, b, c⟩ := s
  obtain ⟨a', b', c'⟩ := t
  simp only [Tri.Sorted] at hs ht
  simp only [Tri.toFinset, Finset.ext_iff, Finset.mem_insert, Finset.mem_singleton] at h
  have h1 := (h a).mp (Or.inl rfl)
  have h2 := (h b).mp (Or.inr (Or.inl rfl))
  have h3 := (h c).mp (Or.inr (Or.inr rfl))
  have h4 := (h a').mpr (Or.inl rfl)
  have h5 := (h b').mpr (Or.inr (Or.inl rfl))
  have h6 := (h c').mpr (Or.inr (Or.inr rfl))
  have ha : a = a' := by omega
  have hc : c = c' := by omega
  have hb : b = b' := by omega
  rw [ha, hb, hc]

/-- The sorted triple of three labels. -/
def sort3 (a b c : Nat) : Tri :=
  if a ≤ b then
    if b ≤ c then (a, b, c) else if a ≤ c then (a, c, b) else (c, a, b)
  else
    if a ≤ c then (b, a, c) else if b ≤ c then (b, c, a) else (c, b, a)

theorem sort3_toFinset (a b c : Nat) : (sort3 a b c).toFinset = {a, b, c} := by
  ext v
  simp only [sort3, Tri.toFinset]
  split_ifs <;> simp <;> omega

theorem sort3_sorted {a b c : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (sort3 a b c).Sorted := by
  unfold sort3 Tri.Sorted
  split_ifs <;> dsimp only <;> omega

/-! ## Complexes as lists -/

def decodeC (l : List Tri) : Complex := (l.map Tri.toFinset).toFinset

def Good (l : List Tri) : Prop := l.Nodup ∧ ∀ t ∈ l, t.Sorted

instance (l : List Tri) : Decidable (Good l) := by
  unfold Good
  infer_instance

theorem decodeC_cons (t : Tri) (l : List Tri) :
    decodeC (t :: l) = insert t.toFinset (decodeC l) := by
  simp [decodeC]

theorem Good.nodup_map {l : List Tri} (hl : Good l) : (l.map Tri.toFinset).Nodup :=
  hl.1.map_on fun _ hx _ hy hxy => Tri.toFinset_injective (hl.2 _ hx) (hl.2 _ hy) hxy

theorem Good.sublist {l l' : List Tri} (hl : Good l) (h : l'.Sublist l) : Good l' :=
  ⟨hl.1.sublist h, fun t ht => hl.2 t (h.subset ht)⟩

theorem card_decodeC {l : List Tri} (hl : Good l) : (decodeC l).card = l.length := by
  rw [decodeC, List.toFinset_card_of_nodup hl.nodup_map, List.length_map]

theorem mem_decodeC {l : List Tri} (hl : Good l) {t : Tri} (ht : t.Sorted) :
    t.toFinset ∈ decodeC l ↔ t ∈ l := by
  simp only [decodeC, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨s, hs, hst⟩
    rwa [← Tri.toFinset_injective (hl.2 s hs) ht hst]
  · intro h
    exact ⟨t, h, rfl⟩

theorem decodeC_filter (l : List Tri) (p : Triangle → Prop) [DecidablePred p] :
    (decodeC l).filter p = decodeC (l.filter fun t => decide (p t.toFinset)) := by
  ext T
  simp only [decodeC, Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hp⟩
    exact ⟨t, ⟨ht, hp⟩, rfl⟩
  · rintro ⟨t, ⟨ht, hp⟩, rfl⟩
    exact ⟨⟨t, ht, rfl⟩, hp⟩

/-! ## Counts -/

def edgeCountL (l : List Tri) (e : Edge) : Nat :=
  (l.filter fun t => t.mem e.1 && t.mem e.2).length

theorem edgeCount_decodeC {l : List Tri} (hl : Good l) (e : Edge) :
    edgeCount (decodeC l) e = edgeCountL l e := by
  have hfilter : (fun t : Tri => decide (e.1 ∈ t.toFinset ∧ e.2 ∈ t.toFinset)) =
      fun t => t.mem e.1 && t.mem e.2 := by
    funext t
    simp only [← Tri.mem_iff, Bool.decide_and, Bool.decide_eq_true]
  rw [edgeCount, edgeFaces, decodeC_filter, hfilter,
    card_decodeC (hl.sublist List.filter_sublist), edgeCountL]

def firstOpenL (l : List Tri) : List Edge → Option Edge
  | [] => none
  | e :: rest => if edgeCountL l e = 1 then some e else firstOpenL l rest

theorem firstOpen_decodeC {l : List Tri} (hl : Good l) (edges : List Edge) :
    firstOpen (decodeC l) edges = firstOpenL l edges := by
  induction edges with
  | nil => rfl
  | cons e rest ih => simp only [firstOpen, firstOpenL, edgeCount_decodeC hl, ih]

def neighborsCountL (n : Nat) (l : List Tri) (v : Nat) : Nat :=
  ((List.range n).filter fun w => w != v && l.any fun t => t.mem v && t.mem w).length

theorem neighbors_card_decodeC (n : Nat) (l : List Tri) (v : Nat) :
    (neighbors n (decodeC l) v).card = neighborsCountL n l v := by
  have hpred : ∀ w, (w ≠ v ∧ ∃ t ∈ decodeC l, v ∈ t ∧ w ∈ t) ↔
      (w != v && l.any fun t => t.mem v && t.mem w) = true := by
    intro w
    simp only [decodeC, List.mem_toFinset, List.mem_map, Bool.and_eq_true, bne_iff_ne,
      ne_eq, List.any_eq_true, Tri.mem_iff]
    constructor
    · rintro ⟨hw, _, ⟨t, ht, rfl⟩, hv, hw'⟩
      exact ⟨hw, t, ht, hv, hw'⟩
    · rintro ⟨hw, t, ht, hv, hw'⟩
      exact ⟨hw, _, ⟨t, ht, rfl⟩, hv, hw'⟩
  have hset : neighbors n (decodeC l) v = ((List.range n).filter fun w =>
      w != v && l.any fun t => t.mem v && t.mem w).toFinset := by
    ext w
    simp only [neighbors, Finset.mem_filter, Finset.mem_range, List.mem_toFinset,
      List.mem_filter, List.mem_range]
    exact and_congr_right fun _ => hpred w
  rw [hset, List.toFinset_card_of_nodup (List.nodup_range.filter _), neighborsCountL]

/-! ## Admissibility -/

def admissibleL (n d : Nat) (seedL l : List Tri) (w : Nat) (e : Edge) : Bool :=
  let t := sort3 w e.1 e.2
  w != e.1 && w != e.2 && !l.contains t &&
    decide (edgeCountL (t :: l) (t.1, t.2.1) ≤ 2) &&
    decide (edgeCountL (t :: l) (t.1, t.2.2) ≤ 2) &&
    decide (edgeCountL (t :: l) (t.2.1, t.2.2) ≤ 2) &&
    decide (neighborsCountL n (t :: l) t.1 ≤ d) &&
    decide (neighborsCountL n (t :: l) t.2.1 ≤ d) &&
    decide (neighborsCountL n (t :: l) t.2.2 ≤ d) &&
    (t.1 != 0 || seedL.contains t)

theorem good_cons_of_admissibleL {n d : Nat} {seedL l : List Tri} {w : Nat} {e : Edge}
    (hl : Good l) (he : e.1 < e.2) (h : admissibleL n d seedL l w e = true) :
    Good (sort3 w e.1 e.2 :: l) := by
  simp only [admissibleL, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  have hw1 := h.1.1.1.1.1.1.1.1.1
  have hw2 := h.1.1.1.1.1.1.1.1.2
  have hnot := h.1.1.1.1.1.1.1.2
  have hsorted := sort3_sorted hw1 hw2 he.ne
  refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, hl.1⟩, ?_⟩
  · simp only [Bool.not_eq_true'] at hnot
    rw [List.contains_iff_mem.mpr hm] at hnot
    exact Bool.noConfusion hnot
  · intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact hsorted
    · exact hl.2 s hs

theorem admissibleL_of_admissible {n d : Nat} {seedL l : List Tri} {w : Nat} {e : Edge}
    (hl : Good l) (hseed : Good seedL) (he : e.1 < e.2)
    (h : admissible n d (decodeC seedL) (decodeC l) (insert w {e.1, e.2})) :
    admissibleL n d seedL l w e = true := by
  set T : Triangle := insert w {e.1, e.2} with hTdef
  obtain ⟨hcard, hnot, hedges, hdeg, hzero⟩ := h
  have hw1 : w ≠ e.1 := by
    rintro rfl
    simp [hTdef, Finset.card_insert_of_notMem, he.ne] at hcard
  have hw2 : w ≠ e.2 := by
    rintro rfl
    simp [hTdef, Finset.card_insert_of_notMem, he.ne] at hcard
  have hsorted := sort3_sorted hw1 hw2 he.ne
  have hT : (sort3 w e.1 e.2).toFinset = T := sort3_toFinset w e.1 e.2
  set t := sort3 w e.1 e.2 with ht
  have htl : t ∉ l := fun h => hnot (by rw [← hT]; exact (mem_decodeC hl hsorted).mpr h)
  have hgood : Good (t :: l) := ⟨List.nodup_cons.mpr ⟨htl, hl.1⟩, by
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact hsorted
    · exact hl.2 s hs⟩
  have hdecode : decodeC (t :: l) = insert T (decodeC l) := by
    rw [decodeC_cons, hT]
  have hmem1 : t.1 ∈ T := by rw [← hT]; simp [Tri.toFinset]
  have hmem2 : t.2.1 ∈ T := by rw [← hT]; simp [Tri.toFinset]
  have hmem3 : t.2.2 ∈ T := by rw [← hT]; simp [Tri.toFinset]
  have hcount (u v : Nat) (hu : u ∈ T) (hv : v ∈ T) (huv : u < v) :
      edgeCountL (t :: l) (u, v) ≤ 2 := by
    rw [← edgeCount_decodeC hgood, hdecode]
    exact hedges u hu v hv huv
  have hneigh (v : Nat) (hv : v ∈ T) : neighborsCountL n (t :: l) v ≤ d := by
    rw [← neighbors_card_decodeC, hdecode]
    exact hdeg v hv
  have hseedt : t.1 ≠ 0 ∨ t ∈ seedL := by
    by_cases h0 : t.1 = 0
    · right
      have h0T : 0 ∈ T := h0 ▸ hmem1
      rw [← mem_decodeC hseed hsorted, hT]
      exact hzero h0T
    · exact Or.inl h0
  have hcontains : l.contains t = false :=
    Bool.eq_false_iff.mpr fun hc => htl (List.contains_iff_mem.mp hc)
  simp only [admissibleL, ← ht, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
    Bool.or_eq_true, Bool.not_eq_true', and_assoc]
  refine ⟨hw1, hw2, hcontains, hcount _ _ hmem1 hmem2 hsorted.1,
    hcount _ _ hmem1 hmem3 (hsorted.1.trans hsorted.2), hcount _ _ hmem2 hmem3 hsorted.2,
    hneigh _ hmem1, hneigh _ hmem2, hneigh _ hmem3, ?_⟩
  rcases hseedt with h0 | hs
  · exact Or.inl h0
  · exact Or.inr (List.contains_iff_mem.mpr hs)

/-! ## The search -/

def checkL (n d : Nat) (seedL : List Tri) (acc : List Tri → Bool) :
    Nat → List Tri → Bool
  | 0, l =>
      match firstOpenL l (allEdges n) with
      | none => acc l
      | some _ => false
  | fuel + 1, l =>
      match firstOpenL l (allEdges n) with
      | none => acc l
      | some e => if 2 * n - 4 ≤ l.length then true else
          (List.range n).all fun w =>
            if admissibleL n d seedL l w e then
              checkL n d seedL acc fuel (sort3 w e.1 e.2 :: l)
            else true

theorem checkL_sound {n d : Nat} {seedL : List Tri} {acc : List Tri → Bool}
    {accept : Complex → Bool} (hseed : Good seedL)
    (hacc : ∀ l, Good l → acc l = true → accept (decodeC l) = true)
    (fuel : Nat) (l : List Tri) (hl : Good l) (h : checkL n d seedL acc fuel l = true) :
    check n d (decodeC seedL) accept fuel (decodeC l) = true := by
  induction fuel generalizing l with
  | zero =>
    simp only [checkL] at h
    simp only [check, firstOpen_decodeC hl]
    cases hopen : firstOpenL l (allEdges n) with
    | none =>
      simp only [hopen] at h
      exact hacc l hl h
    | some e => simp [hopen] at h
  | succ fuel ih =>
    simp only [checkL] at h
    simp only [check, firstOpen_decodeC hl]
    cases hopen : firstOpenL l (allEdges n) with
    | none =>
      simp only [hopen] at h
      exact hacc l hl h
    | some e =>
      simp only [hopen] at h
      have he : e.1 < e.2 := by
        have hmem := (firstOpen_some (P := decodeC l)
          (by rw [firstOpen_decodeC hl]; exact hopen)).1
        exact (mem_allEdges.mp hmem).1
      simp only [card_decodeC hl]
      by_cases hsize : 2 * n - 4 ≤ l.length
      · simp [hsize]
      · simp only [hsize, ↓reduceIte] at h ⊢
        rw [List.all_eq_true] at h ⊢
        intro w hw
        have hw' := h w hw
        by_cases hadm : admissible n d (decodeC seedL) (decodeC l) (insert w {e.1, e.2})
        · have hL := admissibleL_of_admissible hl hseed he hadm
          simp only [hL, ↓reduceIte] at hw'
          have hchild := ih _ (good_cons_of_admissibleL hl he hL) hw'
          rw [decodeC_cons, sort3_toFinset] at hchild
          simp only [hadm, ↓reduceIte]
          exact hchild
        · simp only [hadm, ↓reduceIte]

theorem checkL_succ_of_children {n d fuel : Nat} {seedL l : List Tri}
    {acc : List Tri → Bool} {edge : Edge}
    (hopen : firstOpenL l (allEdges n) = some edge)
    (hchild : ∀ w : Fin n, admissibleL n d seedL l w.val edge = true →
      checkL n d seedL acc fuel (sort3 w.val edge.1 edge.2 :: l) = true) :
    checkL n d seedL acc (fuel + 1) l = true := by
  simp only [checkL, hopen]
  split
  · rfl
  · apply List.all_eq_true.mpr
    intro w hw
    split
    · rename_i hadm
      exact hchild ⟨w, List.mem_range.mp hw⟩ hadm
    · rfl

/-- One kernel check settles the open edge and every pruned child. -/
theorem checkL_succ_of_kids {n d fuel : Nat} {seedL l : List Tri}
    {acc : List Tri → Bool} {edge : Edge} (kids : List Nat)
    (hcheck : (decide (firstOpenL l (allEdges n) = some edge) &&
      (List.range n).all fun w => kids.contains w || !admissibleL n d seedL l w edge) = true)
    (hkids : ∀ w ∈ kids, checkL n d seedL acc fuel (sort3 w edge.1 edge.2 :: l) = true) :
    checkL n d seedL acc (fuel + 1) l = true := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    List.contains_iff_mem, Bool.not_eq_true'] at hcheck
  refine checkL_succ_of_children hcheck.1 fun w hw => ?_
  rcases hcheck.2 w.val (List.mem_range.mpr w.isLt) with h | h
  · exact hkids w.val h
  · rw [h] at hw
    exact absurd hw Bool.false_ne_true

/-! ## Seeds and leaves -/

def fanL (d : Nat) : List Tri :=
  (List.range d).map fun i => sort3 0 (i + 1) (if i + 1 = d then 1 else i + 2)

theorem decodeC_fanL (d : Nat) : decodeC (fanL d) = fan d := by
  ext T
  simp [decodeC, fanL, fan, sort3_toFinset]

/-- A vertex at which `ReachableLinks` fails: its link is empty, or no neighbor reaches all
neighbors. -/
def RejectedAt (n : Nat) (P : Complex) (v : Nat) : Prop :=
  v < n ∧ ¬ ∃ a ∈ neighbors n P v, ∀ b ∈ neighbors n P v, b ∈ linkReach n P v a n

instance (n : Nat) (P : Complex) (v : Nat) : Decidable (RejectedAt n P v) := by
  unfold RejectedAt
  infer_instance

theorem not_reachableLinks_of_rejectedAt {n : Nat} {P : Complex} {v : Nat}
    (h : RejectedAt n P v) : ¬ ReachableLinks n P :=
  fun hr => h.2 (hr.2 v (Finset.mem_range.mpr h.1))

/-! ## Bit masks of the search state

The edge counts of a node are read from three masks, of the edge keys lying in
at least one, two and three of its triangles; the neighbors of a vertex are a
vertex mask. Each fast function agrees with the list function it replaces. -/

/-- Bit `16 * min x y + max x y` when both labels are below sixteen. -/
def pairBit (x y : Nat) : Nat :=
  bif Nat.blt x 16 && Nat.blt y 16 then 1 <<< pairKey (orderedPair x y) else 0

/-- The edges of a triangle, as a mask of edge keys. -/
def triMask (t : Tri) : Nat := pairBit t.1 t.2.1 ||| pairBit t.1 t.2.2 ||| pairBit t.2.1 t.2.2

theorem testBit_pairBit {x y u v : Nat} (huv : u < v) (hv : v < 16) :
    (pairBit x y).testBit (pairKey (u, v)) = decide ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by
  unfold pairBit
  by_cases hxy : x < 16 ∧ y < 16
  · have hb : (Nat.blt x 16 && Nat.blt y 16) = true := by
      rw [Bool.and_eq_true]
      exact ⟨Nat.blt_eq.mpr hxy.1, Nat.blt_eq.mpr hxy.2⟩
    rw [hb, Bool.cond_true, Nat.one_shiftLeft, Nat.testBit_two_pow]
    apply decide_eq_decide.mpr
    unfold pairKey orderedPair
    simp only
    constructor
    · intro h
      rcases Nat.le_total x y with hle | hle
      · rw [Nat.min_eq_left hle, Nat.max_eq_right hle] at h
        left
        omega
      · rw [Nat.min_eq_right hle, Nat.max_eq_left hle] at h
        right
        omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rw [Nat.min_eq_left (Nat.le_of_lt huv), Nat.max_eq_right (Nat.le_of_lt huv)]
      · rw [Nat.min_eq_right (Nat.le_of_lt huv), Nat.max_eq_left (Nat.le_of_lt huv)]
  · have hb : (Nat.blt x 16 && Nat.blt y 16) = false := by
      rw [Bool.eq_false_iff]
      intro h
      rw [Bool.and_eq_true] at h
      exact hxy ⟨Nat.blt_eq.mp h.1, Nat.blt_eq.mp h.2⟩
    rw [hb, Bool.cond_false, Nat.zero_testBit]
    symm
    rw [decide_eq_false_iff_not]
    omega

theorem testBit_triMask (t : Tri) {u v : Nat} (huv : u < v) (hv : v < 16) :
    (triMask t).testBit (pairKey (u, v)) = (t.mem u && t.mem v) := by
  obtain ⟨a, b, c⟩ := t
  simp only [triMask, Nat.testBit_or, testBit_pairBit huv hv, Tri.mem]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
  omega

/-- Masks of the keys set in at least one, two and three of the masks. -/
def countSets : List Nat → Nat × Nat × Nat
  | [] => (0, 0, 0)
  | m :: ms =>
    let r := countSets ms
    (r.1 ||| m, r.2.1 ||| (r.1 &&& m), r.2.2 ||| (r.2.1 &&& m))

theorem testBit_countSets (j : Nat) : ∀ l : List Nat,
    (countSets l).1.testBit j = decide (1 ≤ l.countP (·.testBit j)) ∧
    (countSets l).2.1.testBit j = decide (2 ≤ l.countP (·.testBit j)) ∧
    (countSets l).2.2.testBit j = decide (3 ≤ l.countP (·.testBit j))
  | [] => by simp [countSets]
  | m :: ms => by
    obtain ⟨h1, h2, h3⟩ := testBit_countSets j ms
    simp only [countSets, Nat.testBit_or, Nat.testBit_and, h1, h2, h3, List.countP_cons]
    cases hm : m.testBit j
    · simp
    · simp only [Bool.and_true, ite_true]
      refine ⟨?_, ?_, ?_⟩ <;> cases ms.countP (·.testBit j) <;> simp
      omega

theorem edgeCountL_eq (l : List Tri) {u v : Nat} (huv : u < v) (hv : v < 16) :
    edgeCountL l (u, v) = (l.map triMask).countP (·.testBit (pairKey (u, v))) := by
  rw [edgeCountL, List.countP_map, ← List.countP_eq_length_filter]
  apply List.countP_congr
  intro t _
  simp only [Function.comp, testBit_triMask t huv hv]

/-- `firstOpenL`, reading every edge count from the count masks. -/
def firstOpenM (m : Nat × Nat × Nat) : List Edge → Option Edge
  | [] => none
  | e :: rest => bif m.1.testBit (pairKey e) && !m.2.1.testBit (pairKey e) then some e
      else firstOpenM m rest

theorem firstOpenM_eq (l : List Tri) :
    ∀ es : List Edge, (∀ e ∈ es, e.1 < e.2 ∧ e.2 < 16) →
      firstOpenM (countSets (l.map triMask)) es = firstOpenL l es
  | [], _ => rfl
  | e :: rest, h => by
    obtain ⟨huv, hv⟩ := h e List.mem_cons_self
    have ih := firstOpenM_eq l rest fun e' he' => h e' (List.mem_cons_of_mem _ he')
    obtain ⟨c1, c2, -⟩ := testBit_countSets (pairKey e) (l.map triMask)
    have hcount := edgeCountL_eq l (u := e.1) (v := e.2) huv hv
    rw [show (e.1, e.2) = e from rfl] at hcount
    simp only [firstOpenM, firstOpenL, c1, c2, ih, hcount]
    generalize (l.map triMask).countP (·.testBit (pairKey e)) = C
    have key : (decide (1 ≤ C) && !decide (2 ≤ C)) = decide (C = 1) := by
      rcases C with _ | _ | C <;> simp
    rw [key]
    by_cases h1 : C = 1 <;> simp [h1]

/-- The vertices of a triangle, as a mask. -/
def triVerts (t : Tri) : Nat := (1 <<< t.1) ||| (1 <<< t.2.1) ||| (1 <<< t.2.2)

/-- The labels sharing a triangle with `v`. -/
def nbrMask (l : List Tri) (v : Nat) : Nat :=
  (l.map fun t => bif t.mem v then triVerts t else 0).foldr (· ||| ·) 0

theorem testBit_nbrMask (l : List Tri) (v w : Nat) :
    (nbrMask l v).testBit w = l.any fun t => t.mem v && t.mem w := by
  induction l with
  | nil => simp [nbrMask]
  | cons t ts ih =>
    simp only [nbrMask, List.map_cons, List.foldr_cons, Nat.testBit_or] at ih ⊢
    rw [ih, List.any_cons]
    congr 1
    cases hv : t.mem v
    · simp
    · obtain ⟨a, b, c⟩ := t
      simp only [Bool.cond_true, triVerts, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
        Tri.mem, Bool.true_and]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
      omega

theorem neighborsCountL_eq (n : Nat) (l : List Tri) (v : Nat) :
    neighborsCountL n l v =
      ((List.range n).filter fun w => w != v && (nbrMask l v).testBit w).length := by
  rw [neighborsCountL]
  congr 1
  apply List.filter_congr
  intro w _
  rw [testBit_nbrMask]

theorem sort3_lt {a b c k : Nat} (ha : a < k) (hb : b < k) (hc : c < k) :
    (sort3 a b c).1 < k ∧ (sort3 a b c).2.1 < k ∧ (sort3 a b c).2.2 < k := by
  unfold sort3
  split_ifs <;> dsimp only <;> omega

theorem edgeCountL_cons_of_mem (t : Tri) (l : List Tri) {u v : Nat} (hu : t.mem u = true)
    (hv : t.mem v = true) : edgeCountL (t :: l) (u, v) = edgeCountL l (u, v) + 1 := by
  simp [edgeCountL, hu, hv]

/-- `admissibleL`, with the edge counts of `l` read from `m`. -/
def admissibleF (n d : Nat) (seedL l : List Tri) (m : Nat × Nat × Nat) (w : Nat) (e : Edge) :
    Bool :=
  let t := sort3 w e.1 e.2
  w != e.1 && w != e.2 && !l.contains t &&
    !m.2.1.testBit (pairKey (t.1, t.2.1)) &&
    !m.2.1.testBit (pairKey (t.1, t.2.2)) &&
    !m.2.1.testBit (pairKey (t.2.1, t.2.2)) &&
    decide (((List.range n).filter fun x => x != t.1 && (nbrMask (t :: l) t.1).testBit x).length
      ≤ d) &&
    decide (((List.range n).filter fun x => x != t.2.1 && (nbrMask (t :: l) t.2.1).testBit x).length
      ≤ d) &&
    decide (((List.range n).filter fun x => x != t.2.2 && (nbrMask (t :: l) t.2.2).testBit x).length
      ≤ d) &&
    (t.1 != 0 || seedL.contains t)

theorem admissibleF_eq {n d : Nat} {seedL l : List Tri} {w : Nat} {e : Edge}
    (he : e.1 < e.2) (h16 : e.2 < 16) (hw : w < 16) :
    admissibleF n d seedL l (countSets (l.map triMask)) w e = admissibleL n d seedL l w e := by
  unfold admissibleF admissibleL
  simp only [← neighborsCountL_eq]
  by_cases hw1 : w = e.1
  · simp [hw1]
  by_cases hw2 : w = e.2
  · simp [hw2]
  have hs := sort3_sorted hw1 hw2 (Nat.ne_of_lt he)
  obtain ⟨-, h2, h3⟩ := sort3_lt hw (Nat.lt_trans he h16) h16
  have hmem : ∀ x, (sort3 w e.1 e.2).mem x = true ↔ x ∈ (sort3 w e.1 e.2).toFinset :=
    fun x => Tri.mem_iff
  have hm1 : (sort3 w e.1 e.2).mem (sort3 w e.1 e.2).1 = true := by simp [Tri.mem]
  have hm2 : (sort3 w e.1 e.2).mem (sort3 w e.1 e.2).2.1 = true := by simp [Tri.mem]
  have hm3 : (sort3 w e.1 e.2).mem (sort3 w e.1 e.2).2.2 = true := by simp [Tri.mem]
  have hedge : ∀ {u v : Nat}, u < v → v < 16 → (sort3 w e.1 e.2).mem u = true →
      (sort3 w e.1 e.2).mem v = true →
      (!(countSets (l.map triMask)).2.1.testBit (pairKey (u, v))) =
        decide (edgeCountL (sort3 w e.1 e.2 :: l) (u, v) ≤ 2) := by
    intro u v huv hv hu hv'
    rw [edgeCountL_cons_of_mem _ _ hu hv', edgeCountL_eq l huv hv,
      (testBit_countSets _ _).2.1]
    generalize (l.map triMask).countP (·.testBit (pairKey (u, v))) = C
    by_cases hC : 2 ≤ C <;> simp [hC] <;> omega
  rw [hedge hs.1 h2 hm1 hm2, hedge (Nat.lt_trans hs.1 hs.2) h3 hm1 hm3, hedge hs.2 h3 hm2 hm3]

theorem firstOpenL_mem {l : List Tri} :
    ∀ {es : List Edge} {e : Edge}, firstOpenL l es = some e → e ∈ es
  | [], _, h => by simp [firstOpenL] at h
  | x :: rest, e, h => by
    simp only [firstOpenL] at h
    split at h
    · cases h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (firstOpenL_mem h)

/-- `checkL`, with the edge counts and neighbor counts read from masks. -/
def checkLF (n d : Nat) (seedL : List Tri) (acc : List Tri → Bool) :
    Nat → List Tri → Bool
  | 0, l =>
      match firstOpenM (countSets (l.map triMask)) (allEdges n) with
      | none => acc l
      | some _ => false
  | fuel + 1, l =>
      match firstOpenM (countSets (l.map triMask)) (allEdges n) with
      | none => acc l
      | some e => if 2 * n - 4 ≤ l.length then true else
          (List.range n).all fun w =>
            if admissibleF n d seedL l (countSets (l.map triMask)) w e then
              checkLF n d seedL acc fuel (sort3 w e.1 e.2 :: l)
            else true

theorem checkLF_eq {n d : Nat} {seedL : List Tri} {acc : List Tri → Bool} (hn : n ≤ 16) :
    ∀ (fuel : Nat) (l : List Tri), checkLF n d seedL acc fuel l = checkL n d seedL acc fuel l := by
  have hedges : ∀ e ∈ allEdges n, e.1 < e.2 ∧ e.2 < 16 := by
    intro e he
    have := mem_allEdges.mp he
    exact ⟨this.1, Nat.lt_of_lt_of_le this.2 hn⟩
  intro fuel
  induction fuel with
  | zero =>
    intro l
    simp only [checkLF, checkL, firstOpenM_eq l _ hedges]
  | succ fuel ih =>
    intro l
    simp only [checkLF, checkL, firstOpenM_eq l _ hedges]
    split
    · rfl
    · rename_i e hopen
      have he := hedges e (firstOpenL_mem hopen)
      split
      · rfl
      · apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true]
        apply forall_congr'
        intro w
        apply imp_congr_right
        intro hw
        rw [admissibleF_eq he.1 he.2 (Nat.lt_of_lt_of_le (List.mem_range.mp hw) hn), ih]

/-- One kernel check settles the open edge and every pruned child. -/
theorem checkLF_succ_of_kids {n d fuel : Nat} {seedL l : List Tri}
    {acc : List Tri → Bool} {edge : Edge} (kids : List Nat)
    (hcheck : (decide (firstOpenM (countSets (l.map triMask)) (allEdges n) = some edge) &&
      (List.range n).all fun w =>
        kids.contains w || !admissibleF n d seedL l (countSets (l.map triMask)) w edge) = true)
    (hkids : ∀ w ∈ kids, checkLF n d seedL acc fuel (sort3 w edge.1 edge.2 :: l) = true) :
    checkLF n d seedL acc (fuel + 1) l = true := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    List.contains_iff_mem, Bool.not_eq_true'] at hcheck
  simp only [checkLF, hcheck.1]
  split
  · rfl
  · apply List.all_eq_true.mpr
    intro w hw
    split
    · rename_i hadm
      rcases hcheck.2 w hw with h | h
      · exact hkids w h
      · rw [h] at hadm
        exact absurd hadm Bool.false_ne_true
    · rfl

/-! ## Closed leaves -/

/-- A witness of the table, with its source triangles listed. -/
structure LeafWitnessL where
  vertices : Nat
  degree : Nat
  sourceL : List Tri
  target : Nat
  permutation : List Nat

def LeafWitnessL.toWitness (w : LeafWitnessL) : LeafWitness :=
  ⟨w.vertices, w.degree, decodeC w.sourceL, w.target, w.permutation⟩

/-- Key of a triple whose last two labels are below sixteen. -/
def triKey (t : Tri) : Nat := (t.1 * 16 + t.2.1) * 16 + t.2.2

def triSet (l : List Tri) : Nat := keyMask (l.map triKey)

def smallTris (l : List Tri) : Bool := l.all fun t => Nat.blt t.2.1 16 && Nat.blt t.2.2 16

theorem decodeC_eq_of_triSet {A B : List Tri} (hA : smallTris A = true) (hB : smallTris B = true)
    (h : triSet A = triSet B) : decodeC A = decodeC B := by
  simp only [smallTris, List.all_eq_true, Bool.and_eq_true, Nat.blt_eq] at hA hB
  have hmem : ∀ {X Y : List Tri}, (∀ t ∈ X, t.2.1 < 16 ∧ t.2.2 < 16) →
      (∀ t ∈ Y, t.2.1 < 16 ∧ t.2.2 < 16) → triSet X = triSet Y → ∀ t ∈ X, t ∈ Y := by
    intro X Y hX hY hXY t ht
    have hbit : (triSet X).testBit (triKey t) = true := by
      rw [triSet, testBit_keyMask]
      exact decide_eq_true (List.mem_map.mpr ⟨t, ht, rfl⟩)
    rw [hXY, triSet, testBit_keyMask, decide_eq_true_iff, List.mem_map] at hbit
    obtain ⟨t', ht', hk⟩ := hbit
    have h1 := hX t ht
    have h2 := hY t' ht'
    obtain ⟨a, b, c⟩ := t
    obtain ⟨a', b', c'⟩ := t'
    simp only [triKey] at hk h1 h2
    have : a' = a ∧ b' = b ∧ c' = c := by omega
    obtain ⟨rfl, rfl, rfl⟩ := this
    exact ht'
  ext T
  simp only [decodeC, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, hmem hA hB h t ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, hmem hB hA h.symm t ht, rfl⟩

/-- Rename the labels of a triple by a permutation and sort them. -/
def renameTri (p : List Nat) (t : Tri) : Tri := sort3 (p.getD t.1 0) (p.getD t.2.1 0) (p.getD t.2.2 0)

theorem toFinset_renameTri (p : List Nat) (t : Tri) :
    (renameTri p t).toFinset = renameTriangle p t.toFinset := by
  rw [renameTri, sort3_toFinset]
  simp only [renameTriangle, Tri.toFinset, Finset.image_insert, Finset.image_singleton]

theorem renameComplex_decodeC (p : List Nat) (l : List Tri) :
    renameComplex p (decodeC l) = decodeC (l.map (renameTri p)) := by
  ext T
  simp only [renameComplex, decodeC, Finset.mem_image, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨renameTri p t, ⟨t, ht, rfl⟩, toFinset_renameTri p t⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t.toFinset, ⟨t, ht, rfl⟩, (toFinset_renameTri p t).symm⟩

/-- The sorted triple of a face with three labels. -/
def faceTri (c : List Nat) : Tri := sort3 (c.getD 0 0) (c.getD 1 0) (c.getD 2 0)

theorem incidenceTriangles_eq (g : Incidence) (h : ∀ c ∈ g.faces, c.length = 3) :
    incidenceTriangles g = decodeC (g.faces.map faceTri) := by
  unfold incidenceTriangles decodeC
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro c hc
  match c, h c hc with
  | [a, b, d], _ =>
    simp only [Function.comp, faceTri, sort3_toFinset, List.getD_cons_zero, List.getD_cons_succ]
    ext x
    simp

/-- `ValidWitness`, comparing the renamed source with the target by triangle keys. -/
def validL (targets : List CensusTarget) (w : LeafWitnessL) : Bool :=
  let g := (targets.getD w.target ⟨"", ⟨0, [], []⟩⟩).incidence
  Nat.blt w.target targets.length && Nat.beq w.permutation.length w.vertices &&
    nodupBelow w.vertices 0 w.permutation && Nat.beq g.vertices w.vertices &&
    g.faces.all (fun c => Nat.beq c.length 3) && smallTris (g.faces.map faceTri) &&
    smallTris (w.sourceL.map (renameTri w.permutation)) &&
    Nat.beq (triSet (w.sourceL.map (renameTri w.permutation))) (triSet (g.faces.map faceTri))

theorem validL_sound {targets : List CensusTarget} {w : LeafWitnessL}
    (h : validL targets w = true) : ValidWitness targets w.toWitness := by
  simp only [validL, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ht, hl⟩, hnd⟩, hv⟩, h3⟩, hgs⟩, hss⟩, heq⟩ := h
  refine ⟨ht, perm_of_nodupBelow hnd hl, hv, ?_⟩
  simp only [LeafWitnessL.toWitness]
  rw [renameComplex_decodeC, incidenceTriangles_eq _ h3]
  exact decodeC_eq_of_triSet hss hgs heq

/-- Every face of the leaf lies in `S` or outside it: `S` is a union of link components. -/
def closedIn (l : List Tri) (v S : Nat) : Bool :=
  l.all fun t => !t.mem v ||
    (Nat.beq (diff (triVerts t) (1 <<< v) &&& S) 0 ||
      Nat.beq (diff (triVerts t) (1 <<< v) &&& S) (diff (triVerts t) (1 <<< v)))

/-- The link of `v` is empty, or splits into `S` and a nonempty rest. -/
def rejectedL (n : Nat) (l : List Tri) (v S : Nat) : Bool :=
  let N := diff (nbrMask l v &&& ((1 <<< n) - 1)) (1 <<< v)
  Nat.blt v n && (Nat.beq N 0 ||
    (Nat.beq (S &&& N) S && !Nat.beq S 0 && !Nat.beq (diff N S) 0 && closedIn l v S))

theorem linkReach_subset {n : Nat} {P : Complex} {v a : Nat} {C : Finset Nat} (ha : a ∈ C)
    (hC : ∀ x ∈ C, ∀ b, linkAdjacent P v x b → b ∈ neighbors n P v → b ∈ C) :
    ∀ k, linkReach n P v a k ⊆ C
  | 0 => by simpa [linkReach] using ha
  | k + 1 => by
    intro b hb
    simp only [linkReach, linkStep, Finset.mem_union, Finset.mem_filter] at hb
    rcases hb with hb | ⟨hn, x, hx, hadj⟩
    · exact linkReach_subset ha hC k hb
    · exact hC x (linkReach_subset ha hC k hx) b hadj hn

theorem mem_neighbors_decodeC {n : Nat} {l : List Tri} {v w : Nat} :
    w ∈ neighbors n (decodeC l) v ↔
      (diff (nbrMask l v &&& ((1 <<< n) - 1)) (1 <<< v)).testBit w = true := by
  simp only [neighbors, Finset.mem_filter, Finset.mem_range, testBit_diff, Nat.testBit_and,
    Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow, testBit_nbrMask,
    Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    List.any_eq_true]
  simp only [decodeC, List.mem_toFinset, List.mem_map, Tri.mem_iff]
  constructor
  · rintro ⟨hw, hne, _, ⟨t, ht, rfl⟩, hv, hw'⟩
    exact ⟨⟨⟨t, ht, hv, hw'⟩, hw⟩, fun h => hne h.symm⟩
  · rintro ⟨⟨⟨t, ht, hv, hw'⟩, hw⟩, hne⟩
    exact ⟨hw, fun h => hne h.symm, _, ⟨t, ht, rfl⟩, hv, hw'⟩

theorem rejectedL_sound {n : Nat} {l : List Tri} {v S : Nat} (h : rejectedL n l v S = true) :
    RejectedAt n (decodeC l) v := by
  unfold rejectedL at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.or_eq_true, Nat.beq_eq,
    Bool.not_eq_true'] at h
  obtain ⟨hv, hN⟩ := h
  have ne_of_beq : ∀ {x : Nat}, x.beq 0 = false → x ≠ 0 := by
    intro x hx h0
    rw [h0] at hx
    exact Bool.noConfusion hx
  refine ⟨hv, ?_⟩
  rintro ⟨a, ha, hall⟩
  have haN := mem_neighbors_decodeC.mp ha
  rcases hN with hN | ⟨⟨⟨hsub, hS⟩, hrest⟩, hcl⟩
  · rw [hN, Nat.zero_testBit] at haN
    exact Bool.false_ne_true haN
  -- the faces through `v` never separate `S` from the other neighbors
  have hface : ∀ x b, linkAdjacent (decodeC l) v x b → x ≠ v → b ≠ v →
      (S.testBit x = true ↔ S.testBit b = true) := by
    rintro x b ⟨hxb, T, hT, hvT, hxT, hbT⟩ hxv hbv
    simp only [decodeC, List.mem_toFinset, List.mem_map] at hT
    obtain ⟨t, ht, rfl⟩ := hT
    have hcl' := List.all_eq_true.mp hcl t ht
    have hvm : t.mem v = true := Tri.mem_iff.mpr hvT
    rw [hvm] at hcl'
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Nat.beq_eq] at hcl'
    have hbit : ∀ y, y ∈ t.toFinset → y ≠ v →
        (diff (triVerts t) (1 <<< v)).testBit y = true := by
      intro y hy hyv
      obtain ⟨p, q, r⟩ := t
      simp only [Tri.toFinset, Finset.mem_insert, Finset.mem_singleton] at hy
      simp only [testBit_diff, triVerts, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
        Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not]
      exact ⟨by omega, fun h => hyv h.symm⟩
    have hx := hbit x hxT hxv
    have hb := hbit b hbT hbv
    rcases hcl' with h0 | h1
    · have hx0 := congrArg (·.testBit x) h0
      have hb0 := congrArg (·.testBit b) h0
      simp only [Nat.testBit_and, hx, hb, Bool.true_and, Nat.zero_testBit] at hx0 hb0
      rw [hx0, hb0]
    · have hx1 := congrArg (·.testBit x) h1
      have hb1 := congrArg (·.testBit b) h1
      simp only [Nat.testBit_and, hx, hb, Bool.true_and] at hx1 hb1
      rw [hx1, hb1]
  have hneq : ∀ y ∈ neighbors n (decodeC l) v, y ≠ v := by
    intro y hy
    simp only [neighbors, Finset.mem_filter] at hy
    exact hy.2.1
  by_cases haS : S.testBit a = true
  · have hsub' : linkReach n (decodeC l) v a n ⊆
        (neighbors n (decodeC l) v).filter fun y => S.testBit y = true := by
      apply linkReach_subset (Finset.mem_filter.mpr ⟨ha, haS⟩)
      intro x hx b hadj hb
      obtain ⟨hxn, hxS⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hb, (hface x b hadj (hneq x hxn) (hneq b hb)).mp hxS⟩
    obtain ⟨b, hbit⟩ := Nat.exists_testBit_of_ne_zero (ne_of_beq hrest)
    rw [testBit_diff, Bool.and_eq_true, Bool.not_eq_true'] at hbit
    have hb := mem_neighbors_decodeC.mpr hbit.1
    have := Finset.mem_filter.mp (hsub' (hall b hb))
    rw [this.2] at hbit
    exact Bool.noConfusion hbit.2
  · have hsub' : linkReach n (decodeC l) v a n ⊆
        (neighbors n (decodeC l) v).filter fun y => S.testBit y = false := by
      apply linkReach_subset (Finset.mem_filter.mpr ⟨ha, by simpa using haS⟩)
      intro x hx b hadj hb
      obtain ⟨hxn, hxS⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hb, ?_⟩
      have := hface x b hadj (hneq x hxn) (hneq b hb)
      cases hSb : S.testBit b
      · rfl
      · rw [this.mpr hSb] at hxS
        exact Bool.noConfusion hxS
    obtain ⟨s, hs⟩ := Nat.exists_testBit_of_ne_zero (ne_of_beq hS)
    have hsN : (diff (nbrMask l v &&& ((1 <<< n) - 1)) (1 <<< v)).testBit s = true := by
      have := congrArg (·.testBit s) hsub
      rw [Nat.testBit_and, hs, Bool.true_and] at this
      exact this
    have := Finset.mem_filter.mp (hsub' (hall s (mem_neighbors_decodeC.mpr hsN)))
    rw [hs] at this
    exact Bool.noConfusion this.2

/-- How a closed leaf of the search is accepted: by a witness of the table, by a vertex whose
link is empty or splits along `S`, or by its number of triangles. -/
inductive LeafHint where
  | witness (index : Nat)
  | rejected (vertex reach : Nat)
  | short

def LeafHint.check (targets : List CensusTarget) (witnesses : List LeafWitnessL) (n : Nat)
    (l : List Tri) : LeafHint → Bool
  | .witness i =>
      match witnesses[i]? with
      | some w => Nat.beq w.vertices n && smallTris l && smallTris w.sourceL &&
          Nat.beq (triSet l) (triSet w.sourceL) && validL targets w
      | none => false
  | .rejected v S => rejectedL n l v S
  | .short => l.length != 2 * n - 4

/-- Closed leaves are accepted through the hint stored with their list. -/
def acceptL (targets : List CensusTarget) (witnesses : List LeafWitnessL)
    (hints : List (List Tri × LeafHint)) (n : Nat) (l : List Tri) : Bool :=
  hints.any fun h => h.1 == l && h.2.check targets witnesses n l

theorem acceptL_sound {targets : List CensusTarget} {witnesses : List LeafWitnessL}
    {hints : List (List Tri × LeafHint)} {n : Nat} {l : List Tri} (hl : Good l)
    (h : acceptL targets witnesses hints n l = true) :
    accept targets (witnesses.map LeafWitnessL.toWitness) n (decodeC l) = true := by
  simp only [acceptL, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨_, hint⟩, _, _, hcheck⟩ := h
  cases hint with
  | witness i =>
    simp only [LeafHint.check] at hcheck
    cases hget : witnesses[i]? with
    | none => simp [hget] at hcheck
    | some w =>
      simp only [hget, Bool.and_eq_true, Nat.beq_eq] at hcheck
      obtain ⟨⟨⟨⟨hn, hsl⟩, hsw⟩, hset⟩, hvalid⟩ := hcheck
      have hsrc : w.toWitness.source = decodeC l :=
        (decodeC_eq_of_triSet hsl hsw hset).symm
      have hlookup : lookup targets (witnesses.map LeafWitnessL.toWitness) n (decodeC l) = true :=
        List.any_eq_true.mpr ⟨w.toWitness, List.mem_map.mpr ⟨w, List.mem_of_getElem? hget, rfl⟩,
          decide_eq_true ⟨hn, hsrc, validL_sound hvalid⟩⟩
      simp [accept, hlookup]
  | rejected v S =>
    simp only [LeafHint.check] at hcheck
    simp [accept, decide_eq_false (not_reachableLinks_of_rejectedAt (rejectedL_sound hcheck))]
  | short =>
    simp only [LeafHint.check, bne_iff_ne, ne_eq] at hcheck
    have hr : ¬ ReachableLinks n (decodeC l) := fun hr => hcheck (by
      rw [← card_decodeC hl]
      exact hr.1)
    simp [accept, decide_eq_false hr]

end Ununfoldability.Vertex.Minima.TriangulationSearch
