module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic

@[expose] public section

/-!
# Exhaustive extension across a boundary edge

This is the completeness argument for the normalized-star census.  A
triangle is a three-element finite set.  The search extends the first edge
incident with exactly one current triangle and checks every admissible next
triangle.  A connected closed target containing the current partial complex
always supplies one of these extensions.  The number of missing target
triangles is the decreasing induction parameter.

The census starts at the star of a maximum-degree vertex in the
triangulation of the original polygonal cell structure.
-/

namespace Ununfoldability.Vertex.Minima.TriangulationSearch

abbrev Triangle := Finset Nat
abbrev Complex := Finset Triangle
abbrev Edge := Nat × Nat

def allEdges (n : Nat) : List Edge :=
  (List.range n).flatMap fun u =>
    ((List.range n).filter fun v => u < v).map fun v => (u, v)

theorem mem_allEdges {n : Nat} {e : Edge} :
    e ∈ allEdges n ↔ e.1 < e.2 ∧ e.2 < n := by
  rcases e with ⟨u, v⟩
  simp only [allEdges, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨x, hx, y, ⟨hy, hxy⟩, hxu, hyv⟩
    subst x
    subst y
    exact ⟨hxy, hy⟩
  · rintro ⟨huv, hv⟩
    exact ⟨u, lt_trans huv hv, v, ⟨hv, huv⟩, rfl, rfl⟩

def edgeFaces (P : Complex) (e : Edge) : Complex :=
  P.filter fun t => e.1 ∈ t ∧ e.2 ∈ t

def edgeCount (P : Complex) (e : Edge) : Nat := (edgeFaces P e).card

def neighbors (n : Nat) (P : Complex) (v : Nat) : Finset Nat :=
  (Finset.range n).filter fun w => w ≠ v ∧ ∃ t ∈ P, v ∈ t ∧ w ∈ t

def triangles (n : Nat) : Finset Triangle := (Finset.range n).powersetCard 3

/-- All pruning conditions are hereditary under taking a subcomplex.  The
last condition fixes the *whole* star of vertex zero at the root. -/
def PartialValid (n d : Nat) (seed P : Complex) : Prop :=
  P ⊆ triangles n ∧
  (∀ e ∈ allEdges n, edgeCount P e ≤ 2) ∧
  (∀ v ∈ Finset.range n, (neighbors n P v).card ≤ d) ∧
  (∀ t ∈ P, 0 ∈ t → t ∈ seed)

instance (n d : Nat) (seed P : Complex) : Decidable (PartialValid n d seed P) := by
  unfold PartialValid
  infer_instance

theorem edgeFaces_mono {P T : Complex} (h : P ⊆ T) (e : Edge) :
    edgeFaces P e ⊆ edgeFaces T e := by
  intro t ht
  obtain ⟨ht, he⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨h ht, he⟩

theorem neighbors_mono {n v : Nat} {P T : Complex} (h : P ⊆ T) :
    neighbors n P v ⊆ neighbors n T v := by
  intro w hw
  obtain ⟨hw, hne, t, ht, hv, hwt⟩ := Finset.mem_filter.mp hw
  exact Finset.mem_filter.mpr ⟨hw, hne, t, h ht, hv, hwt⟩

theorem PartialValid.mono {n d : Nat} {seed P T : Complex}
    (hT : PartialValid n d seed T) (hPT : P ⊆ T) :
    PartialValid n d seed P := by
  refine ⟨hPT.trans hT.1, ?_, ?_, ?_⟩
  · intro e he
    exact (Finset.card_le_card (edgeFaces_mono hPT e)).trans (hT.2.1 e he)
  · intro v hv
    exact (Finset.card_le_card (neighbors_mono hPT)).trans (hT.2.2.1 v hv)
  · intro t ht hzero
    exact hT.2.2.2 t (hPT ht) hzero

def firstOpen (P : Complex) : List Edge → Option Edge
  | [] => none
  | e :: rest => if edgeCount P e = 1 then some e else firstOpen P rest

theorem firstOpen_some {P : Complex} {edges : List Edge} {e : Edge}
    (h : firstOpen P edges = some e) : e ∈ edges ∧ edgeCount P e = 1 := by
  induction edges with
  | nil => simp [firstOpen] at h
  | cons a rest ih =>
    by_cases ha : edgeCount P a = 1
    · have hae : a = e := by simpa [firstOpen, ha] using h
      subst e
      exact ⟨by simp, ha⟩
    · have hr : firstOpen P rest = some e := by simpa [firstOpen, ha] using h
      obtain ⟨he, hc⟩ := ih hr
      exact ⟨by simp [he], hc⟩

theorem firstOpen_none {P : Complex} {edges : List Edge}
    (h : firstOpen P edges = none) : ∀ e ∈ edges, edgeCount P e ≠ 1 := by
  induction edges with
  | nil => simp
  | cons a rest ih =>
    have ha : edgeCount P a ≠ 1 := by
      intro ha
      simp [firstOpen, ha] at h
    have hr : firstOpen P rest = none := by simpa [firstOpen, ha] using h
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ha
    · exact ih hr e he

theorem firstOpen_none_of_closed {n : Nat} {T : Complex}
    (hclosed : ∀ e ∈ allEdges n, edgeCount T e = 0 ∨ edgeCount T e = 2) :
    firstOpen T (allEdges n) = none := by
  cases h : firstOpen T (allEdges n) with
  | none => rfl
  | some e =>
    obtain ⟨he, hc⟩ := firstOpen_some h
    rcases hclosed e he with hz | ht <;> omega

/-- The usual edge-adjacency connectedness, expressed by the finite-cut
criterion.  It concerns only the target triangulation's dual graph. -/
def DualConnected (n : Nat) (T : Complex) : Prop :=
  ∀ P : Complex, P ⊆ T → P.Nonempty → P ≠ T →
    ∃ e ∈ allEdges n, ∃ s ∈ P, ∃ t ∈ T,
      t ∉ P ∧ e.1 ∈ s ∧ e.2 ∈ s ∧ e.1 ∈ t ∧ e.2 ∈ t

/-- A proper nonempty partial subcomplex of a closed dual-connected target
has a boundary edge.  This is the reason that extension cannot get stuck. -/
theorem exists_open_edge {n : Nat} {P T : Complex}
    (hclosed : ∀ e ∈ allEdges n, edgeCount T e = 0 ∨ edgeCount T e = 2)
    (hdual : DualConnected n T) (hPT : P ⊆ T)
    (hP : P.Nonempty) (hne : P ≠ T) :
    ∃ e ∈ allEdges n, edgeCount P e = 1 := by
  obtain ⟨e, he, s, hs, t, ht, htn, hes, hes', het, het'⟩ :=
    hdual P hPT hP hne
  have hsP : s ∈ edgeFaces P e := Finset.mem_filter.mpr ⟨hs, hes, hes'⟩
  have htT : t ∈ edgeFaces T e := Finset.mem_filter.mpr ⟨ht, het, het'⟩
  have htP : t ∉ edgeFaces P e := fun h => htn (Finset.mem_filter.mp h).1
  have hsub : insert t (edgeFaces P e) ⊆ edgeFaces T e := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact htT
    · exact edgeFaces_mono hPT e hz
  have hupper := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem htP] at hupper
  have hpositive : 0 < (edgeFaces P e).card := Finset.card_pos.mpr ⟨s, hsP⟩
  rcases hclosed e he with hz | htwo
  · dsimp [edgeCount] at hz
    omega
  · refine ⟨e, he, ?_⟩
    dsimp [edgeCount] at htwo ⊢
    omega

/-- The selected boundary edge has an uninserted target triangle. -/
theorem next_triangle {n : Nat} {P T : Complex} {e : Edge}
    (hclosed : ∀ a ∈ allEdges n, edgeCount T a = 0 ∨ edgeCount T a = 2)
    (hPT : P ⊆ T) (he : e ∈ allEdges n) (hc : edgeCount P e = 1) :
    ∃ t ∈ T, t ∉ P ∧ e.1 ∈ t ∧ e.2 ∈ t := by
  have hsub := edgeFaces_mono hPT e
  have hcard := Finset.card_le_card hsub
  have htwo : edgeCount T e = 2 := by
    rcases hclosed e he with hzero | htwo
    · dsimp [edgeCount] at hc hzero
      omega
    · exact htwo
  have hlt : (edgeFaces P e).card < (edgeFaces T e).card := by
    change edgeCount P e < edgeCount T e
    omega
  obtain ⟨t, ht⟩ := Finset.sdiff_nonempty_of_card_lt_card hlt
  obtain ⟨htT, htP⟩ := Finset.mem_sdiff.mp ht
  obtain ⟨ht, hu, hv⟩ := Finset.mem_filter.mp htT
  refine ⟨t, ht, ?_, hu, hv⟩
  intro htp
  exact htP (Finset.mem_filter.mpr ⟨htp, hu, hv⟩)

/-- Only edges and vertices of the inserted triangle can change their counts. -/
def admissible (n d : Nat) (seed P : Complex) (t : Triangle) : Prop :=
  t.card = 3 ∧ t ∉ P ∧
    (∀ u ∈ t, ∀ v ∈ t, u < v → edgeCount (insert t P) (u, v) ≤ 2) ∧
    (∀ v ∈ t, (neighbors n (insert t P) v).card ≤ d) ∧ (0 ∈ t → t ∈ seed)

instance (n d : Nat) (seed P : Complex) (t : Triangle) :
    Decidable (admissible n d seed P t) := by
  unfold admissible
  infer_instance

/-- An extension across a fixed edge is determined by its third vertex. -/
private theorem triangle_third_vertex {n : Nat} {e : Edge} {t : Triangle}
    (he : e ∈ allEdges n) (ht : t ∈ triangles n) (hu : e.1 ∈ t) (hv : e.2 ∈ t) :
    ∃ w ∈ List.range n, t = insert w {e.1, e.2} := by
  have huv := (mem_allEdges.mp he).1.ne
  obtain ⟨hbound, hcard⟩ := Finset.mem_powersetCard.mp ht
  have hpair : ({e.1, e.2} : Triangle) ⊆ t :=
    Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)
  have hpairCard : ({e.1, e.2} : Triangle).card = 2 := by simp [huv]
  have hproper : ({e.1, e.2} : Triangle) ⊂ t := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hpair, ?_⟩
    intro heq
    rw [heq, hcard] at hpairCard
    contradiction
  obtain ⟨w, hwt, hw⟩ := Finset.exists_of_ssubset hproper
  refine ⟨w, List.mem_range.mpr (Finset.mem_range.mp (hbound hwt)), ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hwt hpair)
  rw [Finset.card_insert_of_notMem hw, hpairCard, hcard]

/-- `accept` is a finite leaf-table lookup.  Failed pruning branches are
irrelevant; all branches that can still contain a target must be checked. -/
def check (n d : Nat) (seed : Complex) (accept : Complex → Bool) :
    Nat → Complex → Bool
  | 0, P =>
      match firstOpen P (allEdges n) with
      | none => accept P
      | some _ => false
  | fuel + 1, P =>
      match firstOpen P (allEdges n) with
      | none => accept P
      | some e => if 2 * n - 4 ≤ P.card then true else
          (List.range n).all fun w =>
            let t : Triangle := insert w {e.1, e.2}
            if admissible n d seed P t then
              check n d seed accept fuel (insert t P)
            else true
termination_by structural fuel _ => fuel

theorem check_at_closed (n d : Nat) (seed : Complex) (accept : Complex → Bool)
    (fuel : Nat) {T : Complex}
    (hclosed : ∀ e ∈ allEdges n, edgeCount T e = 0 ∨ edgeCount T e = 2) :
    check n d seed accept fuel T = accept T := by
  have hnone := firstOpen_none_of_closed hclosed
  cases fuel <;> simp [check, hnone]

/-- Replay child searches independently, with the opening edge computed from the parent. -/
theorem check_succ_of_children {n d fuel : Nat} {seed P : Complex} {accept : Complex → Bool}
    {edge : Edge} (hopen : firstOpen P (allEdges n) = some edge)
    (hchild : ∀ w : Fin n,
      let triangle : Triangle := insert w.val {edge.1, edge.2}
      admissible n d seed P triangle → check n d seed accept fuel (insert triangle P) = true) :
    check n d seed accept (fuel + 1) P = true := by
  simp only [check, hopen]
  split
  · rfl
  · apply List.all_eq_true.mpr
    intro w hw
    let triangle : Triangle := insert w {edge.1, edge.2}
    change (if admissible n d seed P triangle then
      check n d seed accept fuel (insert triangle P) else true) = true
    by_cases hadmissible : admissible n d seed P triangle
    · rw [ite_eq_left hadmissible]
      exact hchild ⟨w, List.mem_range.mp hw⟩ hadmissible
    · rw [ite_eq_right hadmissible]

/-- Completeness of the boundary-extension search.  The hypotheses are
ordinary target-complex properties, not assumed membership in the census. -/
theorem check_complete {n d fuel : Nat} {seed P T : Complex}
    {accept : Complex → Bool}
    (hvalid : PartialValid n d seed T)
    (hclosed : ∀ e ∈ allEdges n, edgeCount T e = 0 ∨ edgeCount T e = 2)
    (hdual : DualConnected n T)
    (hbound : T.card ≤ 2 * n - 4)
    (hPT : P ⊆ T) (hP : P.Nonempty)
    (hfuel : T.card ≤ P.card + fuel)
    (hcheck : check n d seed accept fuel P = true) : accept T = true := by
  induction fuel generalizing P with
  | zero =>
    have heq : P = T := Finset.eq_of_subset_of_card_le hPT (by omega)
    subst P
    rwa [check_at_closed n d seed accept 0 hclosed] at hcheck
  | succ fuel ih =>
    by_cases heq : P = T
    · subst P
      rwa [check_at_closed n d seed accept (fuel + 1) hclosed] at hcheck
    · obtain ⟨e, he⟩ : ∃ e, firstOpen P (allEdges n) = some e := by
        cases hop : firstOpen P (allEdges n) with
        | none =>
          obtain ⟨a, ha, hc⟩ := exists_open_edge hclosed hdual hPT hP heq
          exact False.elim (firstOpen_none hop a ha hc)
        | some e => exact ⟨e, rfl⟩
      have hlt : P.card < T.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hPT, heq⟩)
      have hlimit : ¬2 * n - 4 ≤ P.card := by omega
      obtain ⟨hemem, hcount⟩ := firstOpen_some he
      obtain ⟨t, htT, htP, htu, htv⟩ := next_triangle hclosed hPT hemem hcount
      have hnew : insert t P ⊆ T := Finset.insert_subset htT hPT
      have hadm : admissible n d seed P t := by
        obtain ⟨hlabels, hcard⟩ := Finset.mem_powersetCard.mp (hvalid.1 htT)
        have hvalid' := hvalid.mono hnew
        refine ⟨hcard, htP, ?_, ?_, hvalid.2.2.2 t htT⟩
        · intro u hu v hv huv
          exact hvalid'.2.1 (u, v) (mem_allEdges.mpr ⟨huv, Finset.mem_range.mp (hlabels hv)⟩)
        · intro v hv
          exact hvalid'.2.2.1 v (hlabels hv)
      have hchild : check n d seed accept fuel (insert t P) = true := by
        have hall : (List.range n).all (fun w =>
            let t : Triangle := insert w {e.1, e.2}
            if admissible n d seed P t then
              check n d seed accept fuel (insert t P) else true) = true := by
          simpa only [check, he, hlimit, ↓reduceIte] using hcheck
        obtain ⟨w, hw, rfl⟩ := triangle_third_vertex hemem (hvalid.1 htT) htu htv
        simpa only [hadm, ↓reduceIte] using List.all_eq_true.mp hall w hw
      apply ih hnew (Finset.insert_nonempty t P) ?_ hchild
      rw [Finset.card_insert_of_notMem htP]
      omega

/-- The root star of the normalized vertex of degree `d`. -/
def fan (d : Nat) : Complex :=
  ((Finset.range d).image fun i =>
    ({0, i + 1, if i + 1 = d then 1 else i + 2} : Triangle))

theorem fan_nonempty {d : Nat} (hd : 0 < d) : (fan d).Nonempty := by
  exact Finset.Nonempty.image (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hd)) _

/-- The final census call starts with the complete normalized star. -/
theorem normalized_target_accepted {n d : Nat} {T : Complex}
    {accept : Complex → Bool}
    (hd : 0 < d) (hseed : fan d ⊆ T)
    (hvalid : PartialValid n d (fan d) T)
    (hclosed : ∀ e ∈ allEdges n, edgeCount T e = 0 ∨ edgeCount T e = 2)
    (hdual : DualConnected n T)
    (hsize : T.card = 2 * n - 4)
    (hcheck : check n d (fan d) accept (2 * n - 4) (fan d) = true) :
    accept T = true :=
  check_complete hvalid hclosed hdual (by omega) hseed (fan_nonempty hd)
    (by omega) hcheck

end Ununfoldability.Vertex.Minima.TriangulationSearch
