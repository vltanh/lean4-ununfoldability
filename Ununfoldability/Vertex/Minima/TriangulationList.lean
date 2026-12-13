module

public import Ununfoldability.Vertex.Minima.TriangulationCertificate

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

/-- How a closed leaf of the search is accepted: by a witness of the table, by a vertex whose
link is not connected, or by its number of triangles. -/
inductive LeafHint where
  | witness (index : Nat)
  | rejected (vertex : Nat)
  | short
  deriving DecidableEq

def LeafHint.check (targets : List CensusTarget) (witnesses : List LeafWitness) (n : Nat)
    (l : List Tri) : LeafHint → Bool
  | .witness i =>
      match witnesses[i]? with
      | some w => decide (w.vertices = n ∧ w.source = decodeC l ∧ ValidWitness targets w)
      | none => false
  | .rejected v => decide (RejectedAt n (decodeC l) v)
  | .short => l.length != 2 * n - 4

/-- Closed leaves are accepted through the hint stored with their list. -/
def acceptL (targets : List CensusTarget) (witnesses : List LeafWitness)
    (hints : List (List Tri × LeafHint)) (n : Nat) (l : List Tri) : Bool :=
  hints.any fun h => h.1 == l && h.2.check targets witnesses n l

theorem acceptL_sound {targets : List CensusTarget} {witnesses : List LeafWitness}
    {hints : List (List Tri × LeafHint)} {n : Nat} {l : List Tri} (hl : Good l)
    (h : acceptL targets witnesses hints n l = true) :
    accept targets witnesses n (decodeC l) = true := by
  simp only [acceptL, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨_, hint⟩, _, _, hcheck⟩ := h
  cases hint with
  | witness i =>
    simp only [LeafHint.check] at hcheck
    cases hget : witnesses[i]? with
    | none => simp [hget] at hcheck
    | some w =>
      simp only [hget, decide_eq_true_eq] at hcheck
      have hlookup : lookup targets witnesses n (decodeC l) = true :=
        List.any_eq_true.mpr ⟨w, List.mem_of_getElem? hget, decide_eq_true hcheck⟩
      simp [accept, hlookup]
  | rejected v =>
    simp only [LeafHint.check, decide_eq_true_eq] at hcheck
    simp [accept, decide_eq_false (not_reachableLinks_of_rejectedAt hcheck)]
  | short =>
    simp only [LeafHint.check, bne_iff_ne, ne_eq] at hcheck
    have hr : ¬ ReachableLinks n (decodeC l) := fun hr => hcheck (by
      rw [← card_decodeC hl]
      exact hr.1)
    simp [accept, decide_eq_false hr]

end Ununfoldability.Vertex.Minima.TriangulationSearch
