module

public import Ununfoldability.Vertex.Minima.Incidence
public import Ununfoldability.Vertex.Noncrossing
public import Ununfoldability.Vertex.Minima.KeyMask

@[expose] public section

/-!
# Incidence checks on bit masks

`Incidence.WellFormed` and `IsRotationSystem` are decided here with vertex,
face and edge sets kept as bit masks: a vertex or face label below sixteen is
bit `v`, and an ordered pair `(a, b)` of such labels is bit `16 * a + b`.
-/

namespace Ununfoldability.Vertex.Minima

/-- Consecutive pairs of a list, closing back to `first`. -/
def edgesAux (first : Nat) : List Nat → List Pair
  | [] => []
  | [x] => [orderedPair x first]
  | x :: y :: rest => orderedPair x y :: edgesAux first (y :: rest)

/-- The boundary edges of a cycle, without indexing into it. -/
def edgesOf : List Nat → List Pair
  | [] => []
  | x :: rest => edgesAux x (x :: rest)

theorem length_edgesAux (first : Nat) : ∀ l : List Nat, (edgesAux first l).length = l.length
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by simp [edgesAux, length_edgesAux first (y :: rest)]

theorem getElem_edgesAux (first : Nat) :
    ∀ (l : List Nat) (i : Nat) (h : i < (edgesAux first l).length),
      (edgesAux first l)[i] = orderedPair (l.getD i 0)
        (if i + 1 < l.length then l.getD (i + 1) 0 else first)
  | [], i, h => by simp [edgesAux] at h
  | [x], i, h => by
    simp [edgesAux] at h
    subst h
    simp [edgesAux]
  | x :: y :: rest, i, h => by
    cases i with
    | zero => simp [edgesAux]
    | succ i =>
      have h' : i < (edgesAux first (y :: rest)).length := by
        simp [edgesAux, length_edgesAux] at h ⊢
        omega
      simp only [edgesAux, List.getElem_cons_succ]
      rw [getElem_edgesAux first (y :: rest) i h']
      simp only [List.getD_cons_succ, List.length_cons]
      congr 1
      by_cases hi : i + 1 < rest.length + 1
      · simp [hi, show i + 1 + 1 < rest.length + 1 + 1 by omega]
      · simp [hi, show ¬(i + 1 + 1 < rest.length + 1 + 1) by omega]

theorem edgesOf_eq (c : List Nat) : edgesOf c = Incidence.boundaryEdges c := by
  cases c with
  | nil => rfl
  | cons x rest =>
    apply List.ext_getElem
    · simp [edgesOf, length_edgesAux, Incidence.boundaryEdges]
    · intro i h1 h2
      simp only [edgesOf, getElem_edgesAux, Incidence.boundaryEdges, List.getElem_map,
        List.getElem_range]
      congr 1
      by_cases hi : i + 1 < rest.length + 1
      · simp only [List.length_cons, hi, ↓reduceIte, Nat.mod_eq_of_lt hi]
      · have : i + 1 = rest.length + 1 := by
          have := h1
          simp only [edgesOf, length_edgesAux, List.length_cons] at this
          omega
        simp only [List.length_cons, ↓reduceIte, this, Nat.mod_self, Nat.lt_irrefl]
        rfl

theorem edgesOf_fun : edgesOf = Incidence.boundaryEdges := funext edgesOf_eq

/-- Masks of the entries occurring at least once, twice and three times. -/
def countMasks : List Nat → Nat × Nat × Nat
  | [] => (0, 0, 0)
  | k :: ks =>
    let r := countMasks ks
    (r.1 ||| 1 <<< k, r.2.1 ||| (r.1 &&& 1 <<< k), r.2.2 ||| (r.2.1 &&& 1 <<< k))

theorem testBit_countMasks (j : Nat) : ∀ l : List Nat,
    (countMasks l).1.testBit j = decide (1 ≤ l.count j) ∧
    (countMasks l).2.1.testBit j = decide (2 ≤ l.count j) ∧
    (countMasks l).2.2.testBit j = decide (3 ≤ l.count j)
  | [] => by simp [countMasks]
  | k :: ks => by
    obtain ⟨h1, h2, h3⟩ := testBit_countMasks j ks
    simp only [countMasks, Nat.testBit_or, Nat.testBit_and, Nat.one_shiftLeft,
      Nat.testBit_two_pow, h1, h2, h3, List.count_cons]
    by_cases hk : k = j
    · subst hk
      simp only [decide_true, Bool.and_true, beq_self_eq_true, ite_true]
      refine ⟨?_, ?_, ?_⟩ <;> cases ks.count k <;> simp
      omega
    · have : (k == j) = false := by simpa using hk
      simp [hk, this]

/-! ## Well-formed incidences -/

namespace Incidence

/-- Face pair condition with the second face given by its vertex mask. -/
def facePairOk (first second : List Nat) : Bool :=
  let common := first.filter fun v => (keyMask second).testBit v
  Nat.ble common.length 2 &&
    (!(Nat.beq common.length 2) ||
      ((pairMask (edgesOf first)).testBit
          (pairKey (orderedPair (common.getD 0 0) (common.getD 1 0))) &&
        (pairMask (edgesOf second)).testBit
          (pairKey (orderedPair (common.getD 0 0) (common.getD 1 0)))))

def facePairsOk : List (List Nat) → Bool
  | [] => true
  | c :: cs => cs.all (facePairOk c) && facePairsOk cs

/-- `WellFormed`, with vertex labels below sixteen. -/
def fastCheck (g : Incidence) : Bool :=
  Nat.ble g.vertices 16 &&
  g.faces.all (fun c => Nat.ble 3 c.length && nodupBelow g.vertices 0 c) &&
  nodupBelow 256 0 (g.edges.map pairKey) &&
  g.edges.all (fun e => Nat.blt e.1 e.2 && Nat.blt e.2 g.vertices) &&
  (let m := countMasks ((g.faces.flatMap edgesOf).map pairKey);
    Nat.beq (m.1 &&& pairMask g.edges) m.1 &&
      g.edges.all fun e => m.2.1.testBit (pairKey e) && !m.2.2.testBit (pairKey e)) &&
  (List.range g.vertices).all (fun v => Nat.ble 3 (degree g v)) &&
  Nat.beq (g.vertices + g.faces.length) (g.edges.length + 2) &&
  Nat.beq ((List.range g.vertices).map (degree g)).sum (2 * g.edges.length) &&
  Nat.beq (g.faces.map List.length).sum (2 * g.edges.length) &&
  facePairsOk g.faces

theorem getD_lt_of_bound {c : List Nat} {V : Nat} (hc : ∀ v ∈ c, v < V) (hV : 0 < V) (i : Nat) :
    c.getD i 0 < V := by
  rw [List.getD_eq_getElem?_getD]
  cases h : c[i]? with
  | none => simpa using hV
  | some v => exact hc v (List.mem_of_getElem? h)

theorem boundaryEdges_bound {c : List Nat} {V : Nat} (hc : ∀ v ∈ c, v < V) (hV : 0 < V) :
    ∀ e ∈ boundaryEdges c, e.1 < V ∧ e.2 < V := by
  intro e he
  unfold boundaryEdges at he
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
  unfold orderedPair
  have h1 := getD_lt_of_bound hc hV i
  have h2 := getD_lt_of_bound hc hV ((i + 1) % c.length)
  constructor
  · exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) h1
  · exact Nat.max_lt.mpr ⟨h1, h2⟩

theorem facePairOk_sound {first second : List Nat} (hf : ∀ v ∈ first, v < 16)
    (hs : ∀ v ∈ second, v < 16) (h : facePairOk first second = true) :
    FacePairValid first second := by
  have hfilter : commonVertices first second = first.filter fun v => (keyMask second).testBit v := by
    unfold commonVertices
    apply List.filter_congr
    intro v _
    rw [testBit_keyMask]
    simp
  have hbf := boundaryEdges_bound hf (by decide)
  have hbs := boundaryEdges_bound hs (by decide)
  unfold facePairOk at h
  simp only [edgesOf_eq] at h
  unfold FacePairValid
  rw [hfilter]
  simp only [Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1, fun h2 => ?_⟩
  rcases h.2 with h' | ⟨h3, h4⟩
  · rw [h2] at h'
    simp at h'
  · have hcommon : ∀ v ∈ first.filter (fun v => (keyMask second).testBit v), v < 16 :=
      fun v hv => hf v (List.mem_filter.mp hv).1
    have hedge : (orderedPair ((first.filter fun v => (keyMask second).testBit v).getD 0 0)
        ((first.filter fun v => (keyMask second).testBit v).getD 1 0)).2 < 16 := by
      unfold orderedPair
      exact Nat.max_lt.mpr ⟨getD_lt_of_bound hcommon (by decide) 0,
        getD_lt_of_bound hcommon (by decide) 1⟩
    exact ⟨(mem_iff_pairMask (fun q hq => (hbf q hq).2) hedge).mpr h3,
      (mem_iff_pairMask (fun q hq => (hbs q hq).2) hedge).mpr h4⟩

theorem facePairsOk_sound :
    ∀ (faces : List (List Nat)), (∀ c ∈ faces, ∀ v ∈ c, v < 16) → facePairsOk faces = true →
      faces.Pairwise FacePairValid
  | [], _, _ => List.Pairwise.nil
  | c :: cs, hb, h => by
    simp only [facePairsOk, Bool.and_eq_true, List.all_eq_true] at h
    refine List.pairwise_cons.mpr ⟨fun d hd => ?_,
      facePairsOk_sound cs (fun c' hc' => hb c' (List.mem_cons_of_mem _ hc')) h.2⟩
    exact facePairOk_sound (hb c List.mem_cons_self) (hb d (List.mem_cons_of_mem _ hd)) (h.1 d hd)

theorem fastCheck_sound (g : Incidence) (h : fastCheck g = true) : g.WellFormed := by
  simp only [fastCheck, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, List.all_eq_true,
    Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hV, hfaces⟩, hedges⟩, hbounds⟩, ⟨hsub, hcount⟩⟩, hdeg⟩, heuler⟩, hdsum⟩,
    hfsum⟩, hpairs⟩ := h
  have hkeys : (g.faces.flatMap edgesOf).map pairKey = (allBoundaryEdges g).map pairKey := by
    rw [edgesOf_fun]
    rfl
  rw [hkeys] at hsub hcount
  have hface : ∀ c ∈ g.faces, 3 ≤ c.length ∧ c.Nodup ∧ ∀ v ∈ c, v < g.vertices := by
    intro c hc
    obtain ⟨hl, hn⟩ := hfaces c hc
    obtain ⟨h1, h2, -⟩ := nodupBelow_sound _ c 0 hn
    exact ⟨hl, h1, h2⟩
  have hV0 : ∀ c ∈ g.faces, 0 < g.vertices ∨ c = [] := by
    intro c hc
    rcases c with _ | ⟨v, _⟩
    · exact Or.inr rfl
    · exact Or.inl (Nat.lt_of_le_of_lt (Nat.zero_le v) ((hface _ hc).2.2 v List.mem_cons_self))
  have hall : ∀ e ∈ allBoundaryEdges g, e.2 < 16 := by
    intro e he
    unfold allBoundaryEdges at he
    obtain ⟨c, hc, he⟩ := List.mem_flatMap.mp he
    rcases hV0 c hc with hpos | rfl
    · exact Nat.lt_of_lt_of_le (boundaryEdges_bound (hface c hc).2.2 hpos e he).2 hV
    · simp [boundaryEdges] at he
  have hedge16 : ∀ e ∈ g.edges, e.2 < 16 := fun e he => by
    have := hbounds e he
    omega
  obtain ⟨hnodup, -, -⟩ := nodupBelow_sound 256 _ 0 hedges
  refine ⟨hface, ?_, hbounds, ?_, ?_, ?_, heuler, hdsum, hfsum, ?_⟩
  · exact List.Nodup.of_map pairKey hnodup
  · intro e he
    have hc1 : 1 ≤ ((allBoundaryEdges g).map pairKey).count (pairKey e) := by
      rw [count_map_pairKey hall (hall e he)]
      exact List.count_pos_iff.mpr he
    have hbit := (testBit_countMasks (pairKey e) ((allBoundaryEdges g).map pairKey)).1
    rw [decide_eq_true hc1, ← hsub, Nat.testBit_and] at hbit
    exact (mem_iff_pairMask hedge16 (hall e he)).mpr (Bool.and_eq_true_iff.mp hbit).2
  · intro e he
    obtain ⟨h2, h3⟩ := hcount e he
    obtain ⟨-, t2, t3⟩ := testBit_countMasks (pairKey e) ((allBoundaryEdges g).map pairKey)
    rw [t2, count_map_pairKey hall (hedge16 e he)] at h2
    simp only [Bool.not_eq_true'] at h3
    rw [t3, count_map_pairKey hall (hedge16 e he)] at h3
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h2 h3
    omega
  · intro v
    exact hdeg v (List.mem_range.mpr v.isLt)
  · intro f h hfh
    have hb : ∀ c ∈ g.faces, ∀ v ∈ c, v < 16 := fun c hc v hv => by
      have := (hface c hc).2.2 v hv
      omega
    have hp := List.pairwise_iff_getElem.mp (facePairsOk_sound g.faces hb hpairs)
    have := hp f h f.isLt h.isLt hfh
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem f.isLt,
      List.getElem?_eq_getElem h.isLt] using this

end Incidence

/-! ## Rotation systems -/

/-- The faces from index `f` on that contain `v`, with their boundary edge masks. -/
def incidentFrom (v : Nat) : Nat → List (List Nat) → List (Nat × Nat)
  | _, [] => []
  | f, c :: cs => bif (keyMask c).testBit v
      then (f, pairMask (edgesOf c)) :: incidentFrom v (f + 1) cs
      else incidentFrom v (f + 1) cs

theorem mem_incidentFrom (v : Nat) :
    ∀ (cs : List (List Nat)) (f0 : Nat) (x : Nat × Nat), x ∈ incidentFrom v f0 cs ↔
      f0 ≤ x.1 ∧ x.1 - f0 < cs.length ∧ v ∈ cs.getD (x.1 - f0) [] ∧
        x.2 = pairMask (Incidence.boundaryEdges (cs.getD (x.1 - f0) []))
  | [], _, x => by simp [incidentFrom]
  | c :: cs, f0, x => by
    have ih := mem_incidentFrom v cs (f0 + 1) x
    by_cases hv : v ∈ c
    · have hb : (keyMask c).testBit v = true := by rw [testBit_keyMask]; simpa using hv
      simp only [incidentFrom, hb, Bool.cond_true, List.mem_cons, ih, edgesOf_eq]
      constructor
      · rintro (rfl | ⟨h1, h2, h3, h4⟩)
        · simp [hv]
        · refine ⟨by omega, by simp; omega, ?_⟩
          rw [show x.1 - f0 = (x.1 - (f0 + 1)) + 1 by omega, List.getD_cons_succ]
          exact ⟨h3, h4⟩
      · rintro ⟨h1, h2, h3, h4⟩
        by_cases hx : x.1 = f0
        · left
          rw [hx, Nat.sub_self, List.getD_cons_zero] at h4
          exact Prod.ext hx h4
        · right
          refine ⟨by omega, by simp at h2; omega, ?_⟩
          rw [show x.1 - f0 = (x.1 - (f0 + 1)) + 1 by omega, List.getD_cons_succ] at h3 h4
          exact ⟨h3, h4⟩
    · have hb : (keyMask c).testBit v = false := by rw [testBit_keyMask]; simpa using hv
      simp only [incidentFrom, hb, Bool.cond_false, ih]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨by omega, by simp; omega, ?_⟩
        rw [show x.1 - f0 = (x.1 - (f0 + 1)) + 1 by omega, List.getD_cons_succ]
        exact ⟨h3, h4⟩
      · rintro ⟨h1, h2, h3, h4⟩
        by_cases hx : x.1 = f0
        · rw [hx, Nat.sub_self, List.getD_cons_zero] at h3
          exact absurd h3 hv
        · refine ⟨by omega, by simp at h2; omega, ?_⟩
          rw [show x.1 - f0 = (x.1 - (f0 + 1)) + 1 by omega, List.getD_cons_succ] at h3 h4
          exact ⟨h3, h4⟩

/-- Keys of the edges from `v` to the other vertices below `n`. -/
def starMask (v n : Nat) : Nat :=
  keyMask (((List.range n).filter fun w => !(Nat.beq w v)).map fun w => pairKey (orderedPair v w))

def rotationOk (g : Incidence) (v : Nat) (rot : List Nat) : Bool :=
  let incident := incidentFrom v 0 g.faces
  let erot := pairMask (edgesOf rot)
  let star := starMask v g.vertices
  Nat.ble 3 rot.length && nodupBelow 16 0 rot &&
    Nat.beq (keyMask rot) (keyMask (incident.map Prod.fst)) &&
    incident.all fun x => incident.all fun y => Nat.beq x.1 y.1 ||
      (erot.testBit (pairKey (orderedPair x.1 y.1)) == !(Nat.beq (x.2 &&& y.2 &&& star) 0))

def rotationsFrom (g : Incidence) : Nat → List (List Nat) → Bool
  | _, [] => true
  | v, r :: rs => rotationOk g v r && rotationsFrom g (v + 1) rs

def fastRotationCheck (g : Incidence) (rotations : VertexRotations) : Bool :=
  Nat.ble g.vertices 16 && Nat.beq rotations.length g.vertices && rotationsFrom g 0 rotations

theorem rotationsFrom_sound (g : Incidence) :
    ∀ (rs : List (List Nat)) (v0 : Nat), rotationsFrom g v0 rs = true →
      ∀ j < rs.length, rotationOk g (v0 + j) (rs.getD j []) = true
  | [], _, _, j, hj => by simp at hj
  | r :: rs, v0, h, j, hj => by
    simp only [rotationsFrom, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have := rotationsFrom_sound g rs (v0 + 1) h.2 j (by simpa using hj)
      rw [show v0 + (j + 1) = v0 + 1 + j by omega]
      simpa using this

theorem orderedPair_snd_lt {a b n : Nat} (ha : a < n) (hb : b < n) : (orderedPair a b).2 < n := by
  unfold orderedPair
  exact Nat.max_lt.mpr ⟨ha, hb⟩

theorem rotationOk_sound {g : Incidence} (hg : g.WellFormed) (hV : g.vertices ≤ 16) {v : Nat}
    (hv : v < g.vertices) {rot : List Nat} (h : rotationOk g v rot = true) :
    IsVertexRotation g v rot := by
  unfold rotationOk at h
  simp only [edgesOf_eq, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq] at h
  obtain ⟨⟨⟨hlen, hnd⟩, hmask⟩, hadj⟩ := h
  obtain ⟨hnodup, hlt, -⟩ := nodupBelow_sound 16 rot 0 hnd
  have hfaceV : ∀ c ∈ g.faces, ∀ w ∈ c, w < g.vertices := fun c hc => (hg.1 c hc).2.2
  have hgetD : ∀ f, ∀ w ∈ g.faces.getD f [], w < g.vertices := by
    intro f w hw
    rw [List.getD_eq_getElem?_getD] at hw
    cases hf : g.faces[f]? with
    | none => simp [hf] at hw
    | some c => rw [hf] at hw; exact hfaceV c (List.mem_of_getElem? hf) w hw
  have hinc : ∀ f, f ∈ incidentFaces g v ↔ ∃ x ∈ incidentFrom v 0 g.faces, x.1 = f := by
    intro f
    unfold incidentFaces
    rw [List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨hf, hc⟩
      exact ⟨(f, pairMask (Incidence.boundaryEdges (g.faces.getD f []))),
        (mem_incidentFrom v g.faces 0 _).mpr ⟨Nat.zero_le _, by simpa using hf,
          by simpa using hc, by simp⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨-, h2, h3, -⟩ := (mem_incidentFrom v g.faces 0 x).mp hx
      simp only [Nat.sub_zero] at h2 h3
      exact ⟨h2, by simpa using h3⟩
  have hrot : ∀ f, f ∈ rot ↔ f ∈ incidentFaces g v := by
    intro f
    have := congrArg (·.testBit f) hmask
    simp only [testBit_keyMask, decide_eq_decide, List.mem_map] at this
    rw [this, hinc]
  have hpair : ∀ x ∈ incidentFrom v 0 g.faces,
      x.2 = pairMask (Incidence.boundaryEdges (g.faces.getD x.1 [])) := by
    intro x hx
    simpa using ((mem_incidentFrom v g.faces 0 x).mp hx).2.2.2
  have hbe : ∀ f, ∀ e ∈ Incidence.boundaryEdges (g.faces.getD f []), e.2 < 16 := by
    intro f e he
    have hpos : 0 < g.vertices := by omega
    exact Nat.lt_of_lt_of_le (Incidence.boundaryEdges_bound (hgetD f) hpos e he).2 hV
  refine ⟨hv, hlen, hnodup, (List.perm_ext_iff_of_nodup hnodup
    ((List.nodup_range).filter _)).mpr hrot, ?_⟩
  intro f hf h' hh hne
  obtain ⟨x, hx, rfl⟩ := (hinc f).mp hf
  obtain ⟨y, hy, rfl⟩ := (hinc h').mp hh
  have hcheck := hadj x hx y hy
  rcases hcheck with heq | hcheck
  · exact absurd heq hne
  have hx16 : x.1 < 16 := hlt x.1 ((hrot x.1).mpr hf)
  have hy16 : y.1 < 16 := hlt y.1 ((hrot y.1).mpr hh)
  rw [mem_iff_pairMask (fun q hq => Incidence.boundaryEdges_bound
      (fun w hw => hlt w hw) (by decide) q hq |>.2) (orderedPair_snd_lt hx16 hy16), hcheck]
  rw [hpair x hx, hpair y hy]
  unfold SharesBoundaryEdgeAt
  constructor
  · intro hz
    have hz' : (pairMask (Incidence.boundaryEdges (g.faces.getD x.1 [])) &&&
        pairMask (Incidence.boundaryEdges (g.faces.getD y.1 [])) &&& starMask v g.vertices) ≠ 0 := by
      intro h0
      rw [h0] at hz
      exact absurd hz (by decide)
    obtain ⟨k, hk⟩ := Nat.exists_testBit_of_ne_zero hz'
    simp only [Nat.testBit_and, Bool.and_eq_true] at hk
    obtain ⟨⟨hkx, hky⟩, hks⟩ := hk
    rw [starMask, testBit_keyMask, decide_eq_true_iff, List.mem_map] at hks
    obtain ⟨w, hw, rfl⟩ := hks
    rw [List.mem_filter, List.mem_range] at hw
    have hw16 : (orderedPair v w).2 < 16 := orderedPair_snd_lt (by omega) (by omega)
    refine ⟨w, List.mem_range.mpr hw.1, fun heq => ?_, ?_, ?_⟩
    · subst heq
      simp at hw
    · exact (mem_iff_pairMask (hbe x.1) hw16).mpr hkx
    · exact (mem_iff_pairMask (hbe y.1) hw16).mpr hky
  · rintro ⟨w, hw, hwv, h1, h2⟩
    have hw' := List.mem_range.mp hw
    have hw16 : (orderedPair v w).2 < 16 := orderedPair_snd_lt (by omega) (by omega)
    have hk : (pairMask (Incidence.boundaryEdges (g.faces.getD x.1 [])) &&&
        pairMask (Incidence.boundaryEdges (g.faces.getD y.1 [])) &&& starMask v g.vertices).testBit
          (pairKey (orderedPair v w)) = true := by
      simp only [Nat.testBit_and, Bool.and_eq_true]
      refine ⟨⟨(mem_iff_pairMask (hbe x.1) hw16).mp h1, (mem_iff_pairMask (hbe y.1) hw16).mp h2⟩,
        ?_⟩
      rw [starMask, testBit_keyMask, decide_eq_true_iff, List.mem_map]
      refine ⟨w, List.mem_filter.mpr ⟨List.mem_range.mpr hw', ?_⟩, rfl⟩
      rw [Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr fun h => hwv (Nat.beq_eq.mp h)
    have : (pairMask (Incidence.boundaryEdges (g.faces.getD x.1 [])) &&&
        pairMask (Incidence.boundaryEdges (g.faces.getD y.1 [])) &&& starMask v g.vertices) ≠ 0 := by
      intro h0
      rw [h0, Nat.zero_testBit] at hk
      exact Bool.false_ne_true hk
    rw [Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr fun h => this (Nat.beq_eq.mp h)

theorem fastRotationCheck_sound {g : Incidence} (hg : g.WellFormed) {rotations : VertexRotations}
    (h : fastRotationCheck g rotations = true) : IsRotationSystem g rotations := by
  simp only [fastRotationCheck, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨hV, hlen⟩, hrs⟩ := h
  refine ⟨hlen, fun v hv => ?_⟩
  have hv' := List.mem_range.mp hv
  have := rotationsFrom_sound g rotations 0 hrs v (by omega)
  rw [Nat.zero_add] at this
  exact rotationOk_sound hg hV hv' this

end Ununfoldability.Vertex.Minima
