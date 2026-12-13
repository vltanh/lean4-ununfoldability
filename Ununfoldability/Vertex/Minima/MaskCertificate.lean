module

public import Ununfoldability.Vertex.Minima.PositionalTables
public import Ununfoldability.Vertex.Minima.FastIncidence

@[expose] public section

/-!
# Support certificates on packed tables

A catalogue entry lists support trails by boundary positions and covers all
model assignments by a binary decision tree whose domains are bit masks:
face `f` owns the bits `f * w, …, f * w + w - 1`, and model `m` of that face
is bit `f * w + m`. Each trail is checked once, together with the mask of the
model choices it supports; a leaf of the tree then only compares two masks.
The face lengths, boundary labels and rotation positions are read from packed
tables, each checked against the incidence and the rotations.

The conclusion is the same finite disjunction as for the explicit checkers:
every model assignment has a noncrossing support trail, satisfies one of the
two explicit exclusion tests, or is a listed residual.
-/

namespace Ununfoldability.Vertex.Minima

/-- A trail step by boundary positions: the face, and the positions of its
entry and exit vertices in that face's cycle. -/
structure PStep where
  face : Nat
  entry : Nat
  exit : Nat
  deriving DecidableEq, Inhabited, Repr

def faceCycle (g : Incidence) (f : Nat) : List Nat := g.faces.getD f []

def PStep.decode (g : Incidence) (s : PStep) : Step :=
  ⟨s.face, (faceCycle g s.face).getD s.entry 0, (faceCycle g s.face).getD s.exit 0⟩

def decodeTrail (g : Incidence) (t : List PStep) : Trail := t.map (PStep.decode g)

/-- Packed per-entry tables: four-bit face lengths, four-bit boundary labels
at key `f * 8 + i`, and four-bit rotation positions at key `v * 16 + f`. -/
structure Layout where
  faces : Nat
  width : Nat
  trails : Nat
  lengths : Nat
  labels : Nat
  positions : Nat
  deriving DecidableEq, Inhabited, Repr

namespace Layout

def length (L : Layout) (f : Nat) : Nat := field L.lengths f 4

def label (L : Layout) (f i : Nat) : Nat := field L.labels (f * 8 + i) 4

def position (L : Layout) (v f : Nat) : Nat := field L.positions (v * 16 + f) 4

end Layout

structure Entry where
  incidence : Incidence
  residuals : List Assignment
  rotations : VertexRotations
  layout : Layout
  boxes : Nat
  trails : List (List PStep)
  deriving Inhabited

/-! ## Checks -/

def checkLabels (L : Layout) (f : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | i, v :: vs => Nat.beq (L.label f i) v && checkLabels L f (i + 1) vs

def checkLengths (L : Layout) : Nat → List (List Nat) → Bool
  | _, [] => true
  | f, c :: cs => Nat.beq (L.length f) c.length && Nat.ble c.length 8 &&
      Nat.ble (field countTable c.length 8) L.width && checkLabels L f 0 c &&
      checkLengths L (f + 1) cs

def checkRow (L : Layout) (v : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | p, f :: fs => Nat.beq (L.position v f) p && checkRow L v (p + 1) fs

def checkPositions (L : Layout) : Nat → List (List Nat) → Bool
  | _, [] => true
  | v, r :: rs => Nat.ble r.length 8 && checkRow L v 0 r && checkPositions L (v + 1) rs

def checkLayout (e : Entry) : Bool :=
  Nat.beq e.layout.faces e.incidence.faces.length && Nat.ble e.layout.faces 16 &&
    Nat.beq e.layout.trails e.trails.length &&
    checkLengths e.layout 0 e.incidence.faces && checkPositions e.layout 0 e.rotations &&
    Incidence.fastCheck e.incidence && fastRotationCheck e.incidence e.rotations

/-- Faces are used once each, positions are in range, consecutive steps meet. -/
def shapeFrom (L : Layout) : Nat → Nat → List PStep → Bool
  | seen, _, [] => Nat.beq seen ((1 <<< L.faces) - 1)
  | seen, x, s :: rest =>
    Nat.blt s.face L.faces && !(seen.testBit s.face) &&
      Nat.blt s.entry (L.length s.face) && Nat.blt s.exit (L.length s.face) &&
      !(Nat.beq s.entry s.exit) && Nat.beq (L.label s.face s.entry) x &&
      shapeFrom L (seen ||| (1 <<< s.face)) (L.label s.face s.exit) rest

def supportField (L : Layout) (s : PStep) : Nat :=
  field supportTable (supportKey (L.length s.face) s.entry s.exit) 128

/-- The model choices supported by a trail, as a domain mask. -/
def boxOf (L : Layout) : List PStep → Nat
  | [] => 0
  | s :: rest => (supportField L s <<< (s.face * L.width)) ||| boxOf L rest

/-- A transition: the common vertex and the rotation positions of the two faces. -/
abbrev Chord := Nat × Nat × Nat

def chordsOf (L : Layout) : List PStep → List Chord
  | s :: t :: rest =>
    (L.label s.face s.exit, L.position (L.label s.face s.exit) s.face,
      L.position (L.label s.face s.exit) t.face) :: chordsOf L (t :: rest)
  | _ => []

def clash (x y : Chord) : Bool :=
  Nat.beq x.1 y.1 && crossTable.testBit (crossKey x.2.1 x.2.2 y.2.1 y.2.2)

def pairwiseFree : List Chord → Bool
  | [] => true
  | x :: rest => rest.all (fun y => !clash x y) && pairwiseFree rest

/-- `shapeFrom`, `boxOf` and `chordsOf` in one pass over the trail. -/
def scanFrom (L : Layout) : Nat → Nat → List PStep → Option (Nat × List Chord)
  | seen, _, [] => bif Nat.beq seen ((1 <<< L.faces) - 1) then some (0, []) else none
  | seen, x, s :: rest =>
    bif Nat.blt s.face L.faces && !(seen.testBit s.face) &&
        Nat.blt s.entry (L.length s.face) && Nat.blt s.exit (L.length s.face) &&
        !(Nat.beq s.entry s.exit) && Nat.beq (L.label s.face s.entry) x then
      match scanFrom L (seen ||| (1 <<< s.face)) (L.label s.face s.exit) rest with
      | some r => some ((supportField L s <<< (s.face * L.width)) ||| r.1,
          match rest with
          | t :: _ => (L.label s.face s.exit, L.position (L.label s.face s.exit) s.face,
              L.position (L.label s.face s.exit) t.face) :: r.2
          | [] => r.2)
      | none => none
    else none

def checkTrail (L : Layout) (box : Nat) : List PStep → Bool
  | [] => false
  | s :: rest => match scanFrom L 0 (L.label s.face s.entry) (s :: rest) with
    | some r => Nat.beq r.1 box && pairwiseFree r.2
    | none => false

def checkTrailsFrom (L : Layout) (boxes : Nat) : Nat → List (List PStep) → Bool
  | _, [] => true
  | j, t :: ts => checkTrail L (field boxes j (L.faces * L.width)) t &&
      checkTrailsFrom L boxes (j + 1) ts

def checkTrails (e : Entry) : Bool := checkTrailsFrom e.layout e.boxes 0 e.trails

/-- A decision tree on domain masks. -/
inductive MaskTree where
  | trail (index : Nat)
  | hull (choice : Assignment)
  | corner (face position other otherPosition : Nat)
  | residual (choice : Assignment)
  | split (face mask : Nat) (yes no : MaskTree)
  deriving Inhabited, Repr

def fieldMask (w f : Nat) : Nat := ((1 <<< w) - 1) <<< (f * w)

def yesDomain (w D f m : Nat) : Nat := diff D (diff (fieldMask w f) m)

def noDomain (w D f m : Nat) : Nat := diff D (fieldMask w f &&& m)

/-- The domain of a single assignment, starting at face `f`. -/
def encode (w : Nat) : Nat → Assignment → Nat
  | _, [] => 0
  | f, j :: js => (1 <<< (f * w + j)) ||| encode w (f + 1) js

def singletonOk (L : Layout) (D : Nat) (a : Assignment) : Bool :=
  Nat.beq (D &&& encode L.width 0 a) D && Nat.beq a.length L.faces && a.all (Nat.blt · L.width)

/-- Every choice left at face `f` forces a corner at position `p`. -/
def cornerFieldOk (L : Layout) (D f p : Nat) : Bool :=
  Nat.beq (diff (D &&& fieldMask L.width f)
    (field cornerTable (cornerKey (L.length f) p) 128 <<< (f * L.width))) 0

def cornerOk (e : Entry) (D f p h q : Nat) : Bool :=
  Nat.blt f e.layout.faces && Nat.blt h e.layout.faces && !(Nat.beq f h) &&
    Nat.blt p (e.layout.length f) && Nat.blt q (e.layout.length h) &&
    Nat.beq (e.layout.label f p) (e.layout.label h q) &&
    Nat.beq (degree e.incidence (e.layout.label f p)) 3 &&
    cornerFieldOk e.layout D f p && cornerFieldOk e.layout D h q

def checkTree (e : Entry) (D : Nat) : MaskTree → Bool
  | .trail j => Nat.blt j e.layout.trails &&
      Nat.beq (D &&& field e.boxes j (e.layout.faces * e.layout.width)) D
  | .hull a => singletonOk e.layout D a &&
      decide (HullExcluded e.incidence (modelTable e.incidence) a)
  | .corner f p h q => cornerOk e D f p h q
  | .residual a => singletonOk e.layout D a && decide (a ∈ e.residuals)
  | .split f m yes no => checkTree e (yesDomain e.layout.width D f m) yes &&
      checkTree e (noDomain e.layout.width D f m) no

def initialDomainFrom (L : Layout) : Nat → Nat
  | 0 => 0
  | f + 1 => initialDomainFrom L f |||
      (((1 <<< field countTable (L.length f) 8) - 1) <<< (f * L.width))

def initialDomain (L : Layout) : Nat := initialDomainFrom L L.faces

theorem checkTree_split {e : Entry} {D f m : Nat} {yes no : MaskTree} (Dy Dn : Nat)
    (hd : (Nat.beq (yesDomain e.layout.width D f m) Dy &&
      Nat.beq (noDomain e.layout.width D f m) Dn) = true)
    (hy : checkTree e Dy yes = true) (hn : checkTree e Dn no = true) :
    checkTree e D (.split f m yes no) = true := by
  simp only [Bool.and_eq_true, Nat.beq_eq] at hd
  simp only [checkTree, hd.1, hd.2, hy, hn, Bool.and_self]

theorem checkTree_initial {e : Entry} {D : Nat} {t : MaskTree}
    (hd : Nat.beq (initialDomain e.layout) D = true) (h : checkTree e D t = true) :
    checkTree e (initialDomain e.layout) t = true := by
  rw [Nat.beq_eq.mp hd]
  exact h

theorem scanFrom_eq (L : Layout) :
    ∀ (t : List PStep) (seen x : Nat), scanFrom L seen x t =
      bif shapeFrom L seen x t then some (boxOf L t, chordsOf L t) else none
  | [], seen, x => by
    simp only [scanFrom, shapeFrom, boxOf, chordsOf]
  | s :: rest, seen, x => by
    have ih := scanFrom_eq L rest (seen ||| (1 <<< s.face)) (L.label s.face s.exit)
    simp only [scanFrom, shapeFrom]
    cases hc : (Nat.blt s.face L.faces && !(seen.testBit s.face) &&
        Nat.blt s.entry (L.length s.face) && Nat.blt s.exit (L.length s.face) &&
        !(Nat.beq s.entry s.exit) && Nat.beq (L.label s.face s.entry) x)
    · simp
    · simp only [Bool.cond_true, Bool.true_and, ih]
      cases shapeFrom L (seen ||| (1 <<< s.face)) (L.label s.face s.exit) rest
      · rfl
      · cases rest with
        | nil => rfl
        | cons t rest' => rfl

theorem checkTrail_cons (L : Layout) (box : Nat) (s : PStep) (rest : List PStep) :
    checkTrail L box (s :: rest) =
      (shapeFrom L 0 (L.label s.face s.entry) (s :: rest) &&
        Nat.beq (boxOf L (s :: rest)) box && pairwiseFree (chordsOf L (s :: rest))) := by
  simp only [checkTrail, scanFrom_eq]
  cases shapeFrom L 0 (L.label s.face s.entry) (s :: rest) <;> rfl

/-! ## Bits -/

theorem testBit_fieldMask (w f i : Nat) :
    (fieldMask w f).testBit i = decide (f * w ≤ i ∧ i < f * w + w) := by
  unfold fieldMask
  rw [Nat.testBit_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases h : f * w ≤ i
  · simp only [ge_iff_le, h, decide_true, Bool.true_and, true_and]
    apply decide_eq_decide.mpr
    omega
  · simp [h]

theorem testBit_of_lt_two_pow {x n i : Nat} (hx : x < 2 ^ n) (hi : n ≤ i) :
    x.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))

/-- Field positions of different faces are different. -/
theorem slot_eq {w f g x y : Nat} (hx : x < w) (hy : y < w) (h : f * w + x = g * w + y) :
    f = g ∧ x = y := by
  have hfg : f = g := by
    rcases Nat.lt_trichotomy f g with hlt | heq | hgt
    · have : (f + 1) * w ≤ g * w := Nat.mul_le_mul_right w hlt
      rw [Nat.succ_mul] at this
      omega
    · exact heq
    · have : (g + 1) * w ≤ f * w := Nat.mul_le_mul_right w hgt
      rw [Nat.succ_mul] at this
      omega
  subst hfg
  exact ⟨rfl, by omega⟩

theorem mem_fieldMask_iff {w f g x : Nat} (hx : x < w) :
    (fieldMask w f).testBit (g * w + x) = true ↔ g = f := by
  rw [testBit_fieldMask, decide_eq_true_iff]
  constructor
  · intro h
    exact (slot_eq hx (show g * w + x - f * w < w by omega) (by omega)).1
  · rintro rfl
    omega

/-! ## Domains -/

/-- Assignment `a` lies in domain `D` when the bit of every chosen model is set. -/
def Fits (w D : Nat) (a : Assignment) : Prop :=
  ∀ f < a.length, D.testBit (f * w + a.getD f 0) = true

theorem fits_split {w D f m : Nat} {a : Assignment} (hw : ∀ g < a.length, a.getD g 0 < w)
    (ha : Fits w D a) : Fits w (yesDomain w D f m) a ∨ Fits w (noDomain w D f m) a := by
  by_cases hm : f < a.length ∧ m.testBit (f * w + a.getD f 0) = true
  · left
    intro g hg
    rw [yesDomain, testBit_diff, testBit_diff, ha g hg]
    by_cases hgf : g = f
    · subst hgf
      rw [hm.2]
      cases (fieldMask w g).testBit (g * w + a.getD g 0) <;> rfl
    · rw [(Bool.not_eq_true _).mp ((mem_fieldMask_iff (f := f) (hw g hg)).not.mpr hgf)]
      rfl
  · right
    intro g hg
    rw [noDomain, testBit_diff, Nat.testBit_and, ha g hg]
    by_cases hgf : g = f
    · subst hgf
      have : m.testBit (g * w + a.getD g 0) = false := by
        cases h : m.testBit (g * w + a.getD g 0)
        · rfl
        · exact absurd ⟨hg, h⟩ hm
      rw [this]
      cases (fieldMask w g).testBit (g * w + a.getD g 0) <;> rfl
    · rw [(Bool.not_eq_true _).mp ((mem_fieldMask_iff (f := f) (hw g hg)).not.mpr hgf)]
      rfl

theorem testBit_encode (w : Nat) :
    ∀ (a : Assignment) (f0 i : Nat), (encode w f0 a).testBit i = true →
      ∃ j < a.length, i = (f0 + j) * w + a.getD j 0
  | [], _, _, h => by simp [encode] at h
  | x :: xs, f0, i, h => by
    simp only [encode, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨0, by simp, by simp [← h]⟩
    · obtain ⟨j, hj, hi⟩ := testBit_encode w xs (f0 + 1) i h
      refine ⟨j + 1, by simp; omega, ?_⟩
      rw [hi, List.getD_cons_succ]
      congr 2
      omega

theorem fits_singleton {w D : Nat} {a b : Assignment} (h : singletonOk L D a = true)
    (hw : L.width = w) (hb : b.length = L.faces) (hbw : ∀ g < b.length, b.getD g 0 < w)
    (hfit : Fits w D b) : b = a := by
  subst hw
  simp only [singletonOk, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨hsub, hlen⟩, hlt⟩ := h
  apply List.ext_getElem (by omega)
  intro g hg _
  have hbit := hfit g hg
  rw [← hsub, Nat.testBit_and] at hbit
  obtain ⟨j, hj, hi⟩ := testBit_encode L.width a 0 _ (Bool.and_eq_true_iff.mp hbit).2
  have hja : a.getD j 0 < L.width := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    exact hlt _ (List.getElem_mem hj)
  obtain ⟨hgj, hv⟩ := slot_eq (hbw g hg) hja (by simpa using hi)
  subst hgj
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg,
    List.getElem?_eq_getElem hj] using hv

/-! ## Layout -/

/-- The facts recorded by `checkLayout`. -/
structure LayoutValid (e : Entry) : Prop where
  faces : e.layout.faces = e.incidence.faces.length
  faces_le : e.layout.faces ≤ 16
  trails : e.layout.trails = e.trails.length
  length : ∀ f < e.layout.faces, e.layout.length f = (faceCycle e.incidence f).length
  length_le : ∀ f < e.layout.faces, (faceCycle e.incidence f).length ≤ 8
  count : ∀ f < e.layout.faces, modelCount (faceCycle e.incidence f).length ≤ e.layout.width
  label : ∀ f < e.layout.faces, ∀ i < (faceCycle e.incidence f).length,
    e.layout.label f i = (faceCycle e.incidence f).getD i 0
  position : ∀ v < e.rotations.length, ∀ p < (e.rotations.getD v []).length,
    e.layout.position v ((e.rotations.getD v []).getD p 0) = p
  rotation_le : ∀ v < e.rotations.length, (e.rotations.getD v []).length ≤ 8
  wellFormed : e.incidence.WellFormed
  rotations : IsRotationSystem e.incidence e.rotations

theorem checkLabels_sound (L : Layout) (f : Nat) :
    ∀ (c : List Nat) (i : Nat), checkLabels L f i c = true →
      ∀ p < c.length, L.label f (i + p) = c.getD p 0
  | [], _, _, p, hp => by simp at hp
  | v :: vs, i, h, p, hp => by
    simp only [checkLabels, Bool.and_eq_true, Nat.beq_eq] at h
    cases p with
    | zero => simpa using h.1
    | succ p =>
      rw [List.getD_cons_succ, ← checkLabels_sound L f vs (i + 1) h.2 p (by simpa using hp)]
      congr 1
      omega

theorem checkLengths_sound (L : Layout) :
    ∀ (cs : List (List Nat)) (f : Nat), checkLengths L f cs = true →
      ∀ j < cs.length, L.length (f + j) = (cs.getD j []).length ∧
        (cs.getD j []).length ≤ 8 ∧ field countTable (cs.getD j []).length 8 ≤ L.width ∧
        ∀ p < (cs.getD j []).length, L.label (f + j) p = (cs.getD j []).getD p 0
  | [], _, _, j, hj => by simp at hj
  | c :: cs, f, h, j, hj => by
    simp only [checkLengths, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨hl, hle⟩, hc⟩, hlab⟩, hrest⟩ := h
    cases j with
    | zero =>
      simp only [Nat.add_zero, List.getD_cons_zero]
      exact ⟨hl, hle, hc, fun p hp => by simpa using checkLabels_sound L f c 0 hlab p hp⟩
    | succ j =>
      have := checkLengths_sound L cs (f + 1) hrest j (by simpa using hj)
      simp only [List.getD_cons_succ]
      rw [show f + (j + 1) = f + 1 + j by omega]
      exact this

theorem checkRow_sound (L : Layout) (v : Nat) :
    ∀ (r : List Nat) (p : Nat), checkRow L v p r = true →
      ∀ q < r.length, L.position v (r.getD q 0) = p + q
  | [], _, _, q, hq => by simp at hq
  | f :: fs, p, h, q, hq => by
    simp only [checkRow, Bool.and_eq_true, Nat.beq_eq] at h
    cases q with
    | zero => simpa using h.1
    | succ q =>
      rw [List.getD_cons_succ, checkRow_sound L v fs (p + 1) h.2 q (by simpa using hq)]
      omega

theorem checkPositions_sound (L : Layout) :
    ∀ (rs : List (List Nat)) (v : Nat), checkPositions L v rs = true →
      ∀ j < rs.length, (rs.getD j []).length ≤ 8 ∧
        ∀ q < (rs.getD j []).length, L.position (v + j) ((rs.getD j []).getD q 0) = q
  | [], _, _, j, hj => by simp at hj
  | r :: rs, v, h, j, hj => by
    simp only [checkPositions, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨hle, hrow⟩, hrest⟩ := h
    cases j with
    | zero =>
      simp only [Nat.add_zero, List.getD_cons_zero]
      exact ⟨hle, fun q hq => by simpa using checkRow_sound L v r 0 hrow q hq⟩
    | succ j =>
      have := checkPositions_sound L rs (v + 1) hrest j (by simpa using hj)
      simp only [List.getD_cons_succ]
      rw [show v + (j + 1) = v + 1 + j by omega]
      exact this

theorem faceCycle_nodup {g : Incidence} (hg : g.WellFormed) (f : Nat) :
    (faceCycle g f).Nodup := by
  unfold faceCycle
  rw [List.getD_eq_getElem?_getD]
  cases h : g.faces[f]? with
  | none => simp
  | some c => exact (hg.1 c (List.mem_of_getElem? h)).2.1

theorem modelCount_eq {g : Incidence} (hg : g.WellFormed) (f : Nat) :
    (modelsFor (faceCycle g f)).length = modelCount (faceCycle g f).length :=
  length_modelsFor_relabel (faceCycle_nodup hg f)

theorem checkLayout_sound (e : Entry) (h : checkLayout e = true) : LayoutValid e := by
  simp only [checkLayout, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hF, hF16⟩, hT⟩, hlen⟩, hpos⟩, hwf⟩, hrot⟩ := h
  have hwf := Incidence.fastCheck_sound _ hwf
  have hlens := checkLengths_sound e.layout e.incidence.faces 0 hlen
  have hposs := checkPositions_sound e.layout e.rotations 0 hpos
  refine ⟨hF, hF16, hT, ?_, ?_, ?_, ?_, ?_, ?_, hwf, fastRotationCheck_sound hwf hrot⟩
  · intro f hf
    simpa [faceCycle] using (hlens f (by omega)).1
  · intro f hf
    exact (hlens f (by omega)).2.1
  · intro f hf
    obtain ⟨_, hle, hc, _⟩ := hlens f (by omega)
    rw [← countTable_spec _ (by unfold faceCycle; omega)]
    exact hc
  · intro f hf i hi
    simpa [faceCycle] using (hlens f (by omega)).2.2.2 i hi
  · intro v hv p hp
    simpa using (hposs v hv).2 p hp
  · intro v hv
    exact (hposs v hv).1

theorem admissible_length :
    ∀ (table : List (List Model)) (a : Assignment), AdmissibleAssignment table a →
      a.length = table.length ∧ ∀ f < a.length, a.getD f 0 < (table.getD f []).length
  | [], [], _ => ⟨rfl, fun f hf => by simp at hf⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | ms :: rest, j :: js, h => by
    obtain ⟨hj, hrest⟩ := h
    obtain ⟨hl, hlt⟩ := admissible_length rest js hrest
    refine ⟨by simp [hl], ?_⟩
    intro f hf
    cases f with
    | zero => simpa using hj
    | succ f => simpa using hlt f (by simpa using hf)

theorem modelTable_getD_faceCycle (g : Incidence) (f : Nat) :
    (modelTable g).getD f [] = modelsFor (faceCycle g f) := by
  unfold modelTable faceCycle
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases g.faces[f]? <;> rfl

/-- Admissible assignments have one in-range model index for each face. -/
theorem admissible_facts {e : Entry} (hv : LayoutValid e) {a : Assignment}
    (ha : a ∈ assignments e.incidence) :
    a.length = e.layout.faces ∧
      ∀ f < a.length, a.getD f 0 < modelCount (faceCycle e.incidence f).length ∧
        a.getD f 0 < e.layout.width := by
  obtain ⟨hl, hlt⟩ := admissible_length _ a ((mem_assignments _ a).mp ha)
  have hlen : a.length = e.layout.faces := by
    rw [hl, hv.faces]
    simp [modelTable]
  refine ⟨hlen, fun f hf => ?_⟩
  have h1 := hlt f hf
  rw [modelTable_getD_faceCycle, modelCount_eq hv.wellFormed] at h1
  exact ⟨h1, Nat.lt_of_lt_of_le h1 (hv.count f (by omega))⟩

theorem testBit_initialDomainFrom (L : Layout) (a : Assignment) :
    ∀ n, n ≤ a.length → (∀ f < n, a.getD f 0 < field countTable (L.length f) 8) →
      ∀ f < n, (initialDomainFrom L n).testBit (f * L.width + a.getD f 0) = true
  | 0, _, _, f, hf => by omega
  | n + 1, hn, hlt, f, hf => by
    simp only [initialDomainFrom, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.one_shiftLeft,
      Nat.testBit_two_pow_sub_one, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hfn : f = n
    · subst hfn
      right
      refine ⟨by omega, ?_⟩
      simpa using hlt f (by omega)
    · left
      exact testBit_initialDomainFrom L a n (by omega) (fun g hg => hlt g (by omega)) f
        (by omega)

theorem fits_initial {e : Entry} (hv : LayoutValid e) {a : Assignment}
    (ha : a ∈ assignments e.incidence) : Fits e.layout.width (initialDomain e.layout) a := by
  obtain ⟨hlen, hlt⟩ := admissible_facts hv ha
  intro f hf
  apply testBit_initialDomainFrom e.layout a e.layout.faces (by omega) _ f (by omega)
  intro g hg
  rw [hv.length g hg, countTable_spec _ (by have := hv.length_le g hg; omega)]
  exact (hlt g (by omega)).1

/-! ## Trails -/

def LabelChain (L : Layout) : Nat → List PStep → Prop
  | _, [] => True
  | x, s :: rest => L.label s.face s.entry = x ∧ LabelChain L (L.label s.face s.exit) rest

theorem shapeFrom_sound (L : Layout) :
    ∀ (t : List PStep) (seen x : Nat), shapeFrom L seen x t = true →
      (∀ s ∈ t, s.face < L.faces ∧ s.entry < L.length s.face ∧ s.exit < L.length s.face ∧
        s.entry ≠ s.exit) ∧
      (t.map PStep.face).Nodup ∧ (∀ s ∈ t, seen.testBit s.face = false) ∧
      (∀ f < L.faces, seen.testBit f = true ∨ f ∈ t.map PStep.face) ∧ LabelChain L x t
  | [], seen, x, h => by
    simp only [shapeFrom, Nat.beq_eq] at h
    refine ⟨by simp, by simp, by simp, fun f hf => Or.inl ?_, trivial⟩
    rw [h, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hf
  | s :: rest, seen, x, h => by
    simp only [shapeFrom, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨hf, hseen⟩, hi⟩, hj⟩, hne⟩, hx⟩, hrest⟩ := h
    have hf : s.face < L.faces := Nat.blt_eq.mp hf
    have hseen : seen.testBit s.face = false := by simpa using hseen
    have hi : s.entry < L.length s.face := Nat.blt_eq.mp hi
    have hj : s.exit < L.length s.face := Nat.blt_eq.mp hj
    have hne : s.entry ≠ s.exit := by
      intro heq
      simp [heq] at hne
    have hx : L.label s.face s.entry = x := Nat.beq_eq.mp hx
    obtain ⟨h1, h2, h3, h4, h5⟩ := shapeFrom_sound L rest _ _ hrest
    have hbit : ∀ f, (seen ||| 1 <<< s.face).testBit f = (seen.testBit f || decide (s.face = f)) := by
      intro f
      rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
    refine ⟨?_, ?_, ?_, ?_, hx, h5⟩
    · intro s' hs'
      rcases List.mem_cons.mp hs' with rfl | hs'
      · exact ⟨hf, hi, hj, hne⟩
      · exact h1 s' hs'
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, h2⟩
      intro hmem
      obtain ⟨s', hs', heq⟩ := List.mem_map.mp hmem
      have := h3 s' hs'
      rw [hbit, heq] at this
      simp at this
    · intro s' hs'
      rcases List.mem_cons.mp hs' with rfl | hs'
      · exact hseen
      · have := h3 s' hs'
        rw [hbit] at this
        exact (Bool.or_eq_false_iff.mp this).1
    · intro f hf'
      rcases h4 f hf' with h | h
      · rw [hbit] at h
        rcases Bool.or_eq_true_iff.mp h with h | h
        · exact Or.inl h
        · exact Or.inr (by rw [List.map_cons, ← of_decide_eq_true h]; exact List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem _ h)

theorem decode_face (g : Incidence) (t : List PStep) :
    (decodeTrail g t).map Step.face = t.map PStep.face := by
  simp [decodeTrail, PStep.decode, Function.comp_def]

theorem length_eq_of_nodup {l : List Nat} {n : Nat} (hl : l.Nodup) (hlt : ∀ x ∈ l, x < n)
    (hall : ∀ x < n, x ∈ l) : l.length = n := by
  have hp : l.Perm (List.range n) := by
    apply (List.perm_ext_iff_of_nodup hl List.nodup_range).mpr
    intro x
    simp only [List.mem_range]
    exact ⟨hlt x, hall x⟩
  simpa using hp.length_eq

theorem getD_mem_of_lt {c : List Nat} {i : Nat} (hi : i < c.length) : c.getD i 0 ∈ c := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

theorem getD_ne_of_ne {c : List Nat} (hc : c.Nodup) {i j : Nat} (hi : i < c.length)
    (hj : j < c.length) (hne : i ≠ j) : c.getD i 0 ≠ c.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj]
  simpa using fun h => hne ((hc.getElem_inj).mp h)

theorem label_eq {e : Entry} (hv : LayoutValid e) {f i : Nat} (hf : f < e.layout.faces)
    (hi : i < e.layout.length f) : e.layout.label f i = (faceCycle e.incidence f).getD i 0 :=
  hv.label f hf i (by rw [← hv.length f hf]; exact hi)

theorem consecutive_decode {e : Entry} (hv : LayoutValid e) :
    ∀ (t : List PStep) (x : Nat),
      (∀ s ∈ t, s.face < e.layout.faces ∧ s.entry < e.layout.length s.face ∧
        s.exit < e.layout.length s.face) →
      LabelChain e.layout x t → consecutive (decodeTrail e.incidence t) = true
  | [], _, _, _ => rfl
  | [_], _, _, _ => rfl
  | s :: t :: rest, x, hb, hc => by
    obtain ⟨_, ht, hc'⟩ := hc
    have hs := hb s List.mem_cons_self
    have ht' := hb t (List.mem_cons_of_mem _ List.mem_cons_self)
    have hrest := consecutive_decode hv (t :: rest) _
      (fun s' hs' => hb s' (List.mem_cons_of_mem _ hs')) ⟨ht, hc'⟩
    simp only [decodeTrail, List.map_cons] at hrest ⊢
    rw [consecutive, hrest, Bool.and_true, beq_iff_eq]
    simp only [PStep.decode]
    rw [← label_eq hv hs.1 hs.2.2, ← label_eq hv ht'.1 ht'.2.1, ht]

theorem testBit_boxOf (L : Layout) :
    ∀ (t : List PStep) (b : Nat), (boxOf L t).testBit b = true →
      ∃ s ∈ t, s.face * L.width ≤ b ∧ (supportField L s).testBit (b - s.face * L.width) = true
  | [], _, h => by simp [boxOf] at h
  | s :: rest, b, h => by
    simp only [boxOf, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hge, hbit⟩ | h
    · exact ⟨s, List.mem_cons_self, hge, hbit⟩
    · obtain ⟨s', hs', hle, hbit⟩ := testBit_boxOf L rest b h
      exact ⟨s', List.mem_cons_of_mem _ hs', hle, hbit⟩

theorem supportField_eq {e : Entry} (hv : LayoutValid e) {s : PStep}
    (hf : s.face < e.layout.faces) (hi : s.entry < e.layout.length s.face)
    (hj : s.exit < e.layout.length s.face) :
    supportField e.layout s =
      supportBits (faceCycle e.incidence s.face).length s.entry s.exit := by
  unfold supportField
  rw [hv.length s.face hf] at hi hj ⊢
  exact supportTable_spec _ (by have := hv.length_le s.face hf; omega) _ hi _ hj

theorem supportBits_lt (k i j : Nat) : supportBits k i j < 2 ^ modelCount k := by
  have := pairBits_lt (orderedPair i j) (modelsFor (List.range k)) 0
  simpa [supportBits, modelCount] using this

/-- A supported pair in the box of a trail belongs to the model with that bit. -/
theorem boxOf_pair {e : Entry} (hv : LayoutValid e) {t : List PStep}
    (hshape : ∀ s ∈ t, s.face < e.layout.faces ∧ s.entry < e.layout.length s.face ∧
      s.exit < e.layout.length s.face)
    (hnodup : (t.map PStep.face).Nodup) {s : PStep} (hs : s ∈ t) {m : Nat}
    (hm : m < e.layout.width)
    (hbit : (boxOf e.layout t).testBit (s.face * e.layout.width + m) = true) :
    orderedPair (PStep.decode e.incidence s).entry (PStep.decode e.incidence s).exit ∈
      (((modelTable e.incidence).getD s.face []).getD m default).pairs := by
  obtain ⟨s', hs', hle, hbit'⟩ := testBit_boxOf e.layout t _ hbit
  obtain ⟨hf', hi', hj'⟩ := hshape s' hs'
  rw [supportField_eq hv hf' hi' hj'] at hbit'
  set c := faceCycle e.incidence s'.face
  have hlt : s.face * e.layout.width + m - s'.face * e.layout.width < e.layout.width := by
    by_contra hge
    have h0 := testBit_of_lt_two_pow (supportBits_lt c.length s'.entry s'.exit)
      (Nat.le_trans (hv.count s'.face hf') (Nat.not_lt.mp hge))
    rw [h0] at hbit'
    exact Bool.false_ne_true hbit'
  obtain ⟨hface, hidx⟩ := slot_eq hm hlt (show s.face * e.layout.width + m =
    s'.face * e.layout.width + (s.face * e.layout.width + m - s'.face * e.layout.width) by omega)
  have hss : s' = s := List.inj_on_of_nodup_map hnodup hs' hs hface.symm
  subst hss
  rw [← hidx] at hbit'
  obtain ⟨-, hlen, hpair⟩ := testBit_pairBits _ _ 0 m hbit'
  rw [Nat.sub_zero] at hlen hpair
  rw [modelTable_getD_faceCycle, getD_modelsFor_relabel (faceCycle_nodup hv.wellFormed _) hlen]
  simp only [PStep.decode, Model.relabel, List.mem_map]
  exact ⟨_, hpair, relabel_orderedPair (fun i => (faceCycle e.incidence s'.face).getD i 0) _ _⟩

/-! ## Noninterlacing -/

/-- The consecutive face transitions of a trail with their common vertex. -/
def transitionList : Trail → List (Nat × Nat × Nat)
  | s :: t :: rest => (s.exit, s.face, t.face) :: transitionList (t :: rest)
  | _ => []

theorem transitionsAt_eq (v : Nat) :
    ∀ T : Trail, consecutive T = true →
      transitionsAt v T = ((transitionList T).filter (fun x => x.1 == v)).map
        (fun x => orderedPair x.2.1 x.2.2)
  | [], _ => rfl
  | [_], _ => rfl
  | s :: t :: rest, h => by
    simp only [consecutive, Bool.and_eq_true, beq_iff_eq] at h
    have ih := transitionsAt_eq v (t :: rest) h.2
    simp only [transitionsAt, transitionList, List.filter_cons]
    by_cases hv : s.exit = v
    · have ht : t.entry = v := h.1 ▸ hv
      simp [hv, ht, ih]
    · simp [hv, ih]

theorem chordsOf_eq {e : Entry} (hv : LayoutValid e) :
    ∀ t : List PStep,
      (∀ s ∈ t, s.face < e.layout.faces ∧ s.exit < e.layout.length s.face) →
      chordsOf e.layout t = (transitionList (decodeTrail e.incidence t)).map
        (fun x => (x.1, e.layout.position x.1 x.2.1, e.layout.position x.1 x.2.2))
  | [], _ => rfl
  | [_], _ => rfl
  | s :: t :: rest, h => by
    have hs := h s List.mem_cons_self
    have ih := chordsOf_eq hv (t :: rest) (fun s' hs' => h s' (List.mem_cons_of_mem _ hs'))
    simp only [decodeTrail, List.map_cons] at ih ⊢
    simp only [chordsOf, transitionList, List.map_cons, ih]
    simp only [PStep.decode, label_eq hv hs.1 hs.2]

theorem transitionList_mem :
    ∀ (T : Trail), (T.map Step.face).Nodup → consecutive T = true → ∀ x ∈ transitionList T,
      x.2.1 ≠ x.2.2 ∧ (∃ s ∈ T, s.face = x.2.1 ∧ s.exit = x.1) ∧
        ∃ s ∈ T, s.face = x.2.2 ∧ s.entry = x.1
  | [], _, _, x, hx => by simp [transitionList] at hx
  | [_], _, _, x, hx => by simp [transitionList] at hx
  | s :: t :: rest, hn, hc, x, hx => by
    simp only [transitionList, List.mem_cons] at hx
    simp only [consecutive, Bool.and_eq_true, beq_iff_eq] at hc
    rw [List.map_cons, List.nodup_cons] at hn
    rcases hx with rfl | hx
    · refine ⟨?_, ⟨s, List.mem_cons_self, rfl, rfl⟩,
        ⟨t, List.mem_cons_of_mem _ List.mem_cons_self, rfl, hc.1.symm⟩⟩
      intro heq
      exact hn.1 (by simp only at heq; rw [heq]; simp)
    · obtain ⟨h1, ⟨s', hs', h2⟩, ⟨s'', hs'', h3⟩⟩ := transitionList_mem (t :: rest) hn.2 hc.2 x hx
      exact ⟨h1, ⟨s', List.mem_cons_of_mem _ hs', h2⟩, ⟨s'', List.mem_cons_of_mem _ hs'', h3⟩⟩

theorem pairwiseFree_sound :
    ∀ l : List Chord, pairwiseFree l = true → l.Pairwise (fun x y => clash x y = false)
  | [], _ => List.Pairwise.nil
  | x :: rest, h => by
    simp only [pairwiseFree, Bool.and_eq_true, List.all_eq_true] at h
    refine List.pairwise_cons.mpr ⟨fun y hy => ?_, pairwiseFree_sound rest h.2⟩
    simpa using h.1 y hy

theorem pairwise_forall_ne {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ {l : List α}, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b
  | [], _, a, ha, _, _, _ => by simp at ha
  | x :: xs, h, a, ha, b, hb, hne => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with hax | hax <;> rcases List.mem_cons.mp hb with hbx | hbx
    · exact absurd (hax.trans hbx.symm) hne
    · subst hax
      exact h.1 b hbx
    · subst hbx
      exact hs _ _ (h.1 a hax)
    · exact pairwise_forall_ne hs h.2 a hax b hbx hne

theorem conflict_symm {p q p' q' : Nat} (h : Conflict p q p' q') : Conflict p' q' p q := by
  unfold Conflict at h ⊢
  rcases h with h | h | h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h.symm)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (PositionsAlternate.symm.mp h))))

theorem orderedPair_cases (a b : Nat) : orderedPair a b = (a, b) ∨ orderedPair a b = (b, a) := by
  unfold orderedPair
  rcases Nat.le_total a b with h | h
  · left; simp [Nat.min_eq_left h, Nat.max_eq_right h]
  · right; simp [Nat.min_eq_right h, Nat.max_eq_left h]

theorem position_eq_idxOf {e : Entry} (hv : LayoutValid e) {v f : Nat}
    (hvl : v < e.rotations.length) (hf : f ∈ e.rotations.getD v []) :
    e.layout.position v f = (e.rotations.getD v []).idxOf f ∧
      (e.rotations.getD v []).idxOf f < 8 := by
  have hi : (e.rotations.getD v []).idxOf f < (e.rotations.getD v []).length :=
    List.idxOf_lt_length_of_mem hf
  have hget : (e.rotations.getD v []).getD ((e.rotations.getD v []).idxOf f) 0 = f := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_idxOf hi
  have := hv.position v hvl _ hi
  rw [hget] at this
  exact ⟨this, Nat.lt_of_lt_of_le hi (hv.rotation_le v hvl)⟩

theorem mem_rotation {e : Entry} (hv : LayoutValid e) {v f : Nat}
    (hf : f < e.incidence.faces.length) (hvf : v ∈ e.incidence.faces.getD f []) :
    v < e.rotations.length ∧ f ∈ e.rotations.getD v [] := by
  have hcyc : e.incidence.faces.getD f [] ∈ e.incidence.faces := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hf, Option.getD_some]
    exact List.getElem_mem hf
  have hvV : v < e.incidence.vertices := (hv.wellFormed.1 _ hcyc).2.2 v hvf
  have hlen := hv.rotations.1
  refine ⟨by omega, ?_⟩
  exact ((hv.rotations.2 v (List.mem_range.mpr hvV)).mem_iff).mpr ⟨hf, hvf⟩

theorem decode_mem {e : Entry} (hv : LayoutValid e) {t : List PStep}
    (hshape : ∀ s ∈ t, s.face < e.layout.faces ∧ s.entry < e.layout.length s.face ∧
      s.exit < e.layout.length s.face ∧ s.entry ≠ s.exit) :
    ∀ s ∈ decodeTrail e.incidence t, s.face < e.incidence.faces.length ∧ s.entry ≠ s.exit ∧
      s.entry ∈ e.incidence.faces.getD s.face [] ∧ s.exit ∈ e.incidence.faces.getD s.face [] := by
  intro s hs
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
  obtain ⟨hf, hi, hj, hne⟩ := hshape p hp
  rw [hv.length p.face hf] at hi hj
  refine ⟨by rw [← hv.faces]; exact hf, getD_ne_of_ne (faceCycle_nodup hv.wellFormed _) hi hj hne,
    getD_mem_of_lt hi, getD_mem_of_lt hj⟩

theorem noninterlacing_of_check {e : Entry} (hv : LayoutValid e) {t : List PStep}
    (hshape : ∀ s ∈ t, s.face < e.layout.faces ∧ s.entry < e.layout.length s.face ∧
      s.exit < e.layout.length s.face ∧ s.entry ≠ s.exit)
    (hnodup : (t.map PStep.face).Nodup)
    (hcons : consecutive (decodeTrail e.incidence t) = true)
    (hfree : pairwiseFree (chordsOf e.layout t) = true) :
    NoninterlacingTrail e.rotations (decodeTrail e.incidence t) := by
  set T := decodeTrail e.incidence t with hT
  have hTn : (T.map Step.face).Nodup := by rw [hT, decode_face]; exact hnodup
  have hmemT := decode_mem hv hshape
  -- every transition has distinct faces in the rotation of its vertex
  have hx : ∀ x ∈ transitionList T, x.2.1 ≠ x.2.2 ∧ x.1 < e.rotations.length ∧
      x.2.1 ∈ e.rotations.getD x.1 [] ∧ x.2.2 ∈ e.rotations.getD x.1 [] := by
    intro x hxT
    obtain ⟨hne, ⟨s, hs, hsf, hse⟩, ⟨s', hs', hsf', hse'⟩⟩ := transitionList_mem T hTn hcons x hxT
    obtain ⟨hf, -, -, hexit⟩ := hmemT s hs
    obtain ⟨hf', -, hentry', -⟩ := hmemT s' hs'
    rw [hsf, hse] at hexit
    rw [hsf', hse'] at hentry'
    rw [hsf] at hf
    rw [hsf'] at hf'
    obtain ⟨hvl, hm⟩ := mem_rotation hv hf hexit
    exact ⟨hne, hvl, hm, (mem_rotation hv hf' hentry').2⟩
  have hP : (transitionList T).Pairwise (fun x y => x.1 = y.1 →
      ¬Conflict ((e.rotations.getD x.1 []).idxOf x.2.1) ((e.rotations.getD x.1 []).idxOf x.2.2)
        ((e.rotations.getD x.1 []).idxOf y.2.1) ((e.rotations.getD x.1 []).idxOf y.2.2)) := by
    have h1 := pairwiseFree_sound _ hfree
    rw [chordsOf_eq hv t (fun s hs => ⟨(hshape s hs).1, (hshape s hs).2.2.1⟩),
      List.pairwise_map] at h1
    refine h1.imp_of_mem ?_
    intro x y hxT hyT hxy hxy1 hconf
    obtain ⟨-, hxl, hx1, hx2⟩ := hx x hxT
    obtain ⟨-, -, hy1, hy2⟩ := hx y hyT
    rw [← hxy1] at hy1 hy2
    obtain ⟨px1, bx1⟩ := position_eq_idxOf hv hxl hx1
    obtain ⟨px2, bx2⟩ := position_eq_idxOf hv hxl hx2
    obtain ⟨py1, by1⟩ := position_eq_idxOf hv hxl hy1
    obtain ⟨py2, by2⟩ := position_eq_idxOf hv hxl hy2
    simp only [clash, hxy1, Nat.beq_refl, Bool.true_and] at hxy
    rw [← hxy1, px1, px2, py1, py2,
      crossTable_spec _ bx1 _ bx2 _ by1 _ by2] at hxy
    exact absurd (decide_eq_true hconf) (by rw [hxy]; decide)
  intro v hv'
  have hvl : v < e.rotations.length := List.mem_range.mp hv'
  rw [transitionsAt_eq v T hcons]
  set C := (transitionList T).filter (fun x => x.1 == v) with hC
  set rot := e.rotations.getD v []
  have hCmem : ∀ x ∈ C, x ∈ transitionList T ∧ x.1 = v := by
    intro x hxC
    rw [hC, List.mem_filter] at hxC
    exact ⟨hxC.1, beq_iff_eq.mp hxC.2⟩
  have hCP : C.Pairwise (fun x y => ¬Conflict (rot.idxOf x.2.1) (rot.idxOf x.2.2)
      (rot.idxOf y.2.1) (rot.idxOf y.2.2)) := by
    refine (hP.filter _).imp_of_mem ?_
    intro x y hxC hyC h
    have hx1 := (hCmem x hxC).2
    have hy1 := (hCmem y hyC).2
    have := h (hx1.trans hy1.symm)
    rwa [hx1] at this
  have hfacts : ∀ x ∈ C, x.2.1 ≠ x.2.2 ∧ x.2.1 ∈ rot ∧ x.2.2 ∈ rot := by
    intro x hxC
    obtain ⟨hxT, hx1⟩ := hCmem x hxC
    obtain ⟨hne, -, h1, h2⟩ := hx x hxT
    rw [hx1] at h1 h2
    exact ⟨hne, h1, h2⟩
  have hidx_inj : ∀ {a b : Nat}, a ∈ rot → rot.idxOf a = rot.idxOf b → a = b := by
    intro a b ha hab
    have hlt : rot.idxOf b < rot.length := hab ▸ List.idxOf_lt_length_of_mem ha
    rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem ha), ← List.getElem_idxOf hlt]
    simp only [hab]
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨x, hxC, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hne, h1, h2⟩ := hfacts x hxC
    rcases orderedPair_cases x.2.1 x.2.2 with h | h <;> rw [h]
    · exact ⟨hne, h1, h2⟩
    · exact ⟨Ne.symm hne, h2, h1⟩
  · unfold transitionEndpoints
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨x, hxC, rfl⟩ := List.mem_map.mp hp
      obtain ⟨hne, -, -⟩ := hfacts x hxC
      rcases orderedPair_cases x.2.1 x.2.2 with h | h <;> rw [h] <;> simp [hne, Ne.symm hne]
    · rw [List.pairwise_map]
      refine hCP.imp_of_mem ?_
      intro x y hxC hyC hc
      obtain ⟨-, hx1, hx2⟩ := hfacts x hxC
      have hd : ∀ a ∈ [x.2.1, x.2.2], ∀ b ∈ [y.2.1, y.2.2], a ≠ b := by
        intro a ha b hb hab
        subst hab
        apply hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
        unfold Conflict
        rcases ha with rfl | rfl <;> rcases hb with h | h <;> rw [h] <;> simp
      intro a ha hb
      have ha' : a ∈ [x.2.1, x.2.2] := by
        rcases orderedPair_cases x.2.1 x.2.2 with h | h <;> rw [h] at ha <;> simp at ha ⊢ <;>
          tauto
      have hb' : a ∈ [y.2.1, y.2.2] := by
        rcases orderedPair_cases y.2.1 y.2.2 with h | h <;> rw [h] at hb <;> simp at hb ⊢ <;>
          tauto
      exact hd a ha' a hb' rfl
  · intro p hp q hq
    obtain ⟨x, hxC, rfl⟩ := List.mem_map.mp hp
    obtain ⟨y, hyC, rfl⟩ := List.mem_map.mp hq
    have halt : ¬PositionsAlternate (rot.idxOf x.2.1) (rot.idxOf x.2.2)
        (rot.idxOf y.2.1) (rot.idxOf y.2.2) := by
      by_cases hxy : x = y
      · subst hxy
        unfold PositionsAlternate
        omega
      · intro halt
        exact pairwise_forall_ne (fun a b h => fun hc => h (conflict_symm hc)) hCP x hxC y hyC hxy
          (Or.inr (Or.inr (Or.inr (Or.inr halt))))
    unfold ChordsInterlace
    rcases orderedPair_cases x.2.1 x.2.2 with hx' | hx' <;>
      rcases orderedPair_cases y.2.1 y.2.2 with hy' | hy' <;> rw [hx', hy'] <;>
      simp only [← PositionsAlternate.swap_left, ← PositionsAlternate.swap_right] <;> exact halt

theorem checkTrail_sound {e : Entry} (hv : LayoutValid e) {box : Nat} {t : List PStep}
    (h : checkTrail e.layout box t = true) :
    (decodeTrail e.incidence t).length = e.incidence.faces.length ∧
    (∀ f ∈ List.range e.incidence.faces.length,
      ((decodeTrail e.incidence t).map Step.face).count f = 1) ∧
    (∀ s ∈ decodeTrail e.incidence t, s.face < e.incidence.faces.length ∧ s.entry ≠ s.exit ∧
      s.entry ∈ e.incidence.faces.getD s.face [] ∧ s.exit ∈ e.incidence.faces.getD s.face []) ∧
    consecutive (decodeTrail e.incidence t) = true ∧
    (∀ s ∈ t, ∀ m < e.layout.width, box.testBit (s.face * e.layout.width + m) = true →
      orderedPair (PStep.decode e.incidence s).entry (PStep.decode e.incidence s).exit ∈
        (((modelTable e.incidence).getD s.face []).getD m default).pairs) ∧
    NoninterlacingTrail e.rotations (decodeTrail e.incidence t) := by
  cases t with
  | nil => simp [checkTrail] at h
  | cons s rest =>
    rw [checkTrail_cons] at h
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨hshape, hbox⟩, hfree⟩ := h
    obtain ⟨h1, h2, -, h4, h5⟩ := shapeFrom_sound _ _ _ _ hshape
    have hall : ∀ f < e.incidence.faces.length, f ∈ (s :: rest).map PStep.face := by
      intro f hf
      rcases h4 f (by rw [hv.faces]; exact hf) with h | h
      · simp at h
      · exact h
    have hlt : ∀ x ∈ (s :: rest).map PStep.face, x < e.incidence.faces.length := by
      intro x hx
      obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hx
      rw [← hv.faces]
      exact (h1 s' hs').1
    have hcons := consecutive_decode hv (s :: rest) _
      (fun s' hs' => ⟨(h1 s' hs').1, (h1 s' hs').2.1, (h1 s' hs').2.2.1⟩) h5
    refine ⟨?_, ?_, decode_mem hv h1, hcons, ?_,
      noninterlacing_of_check hv h1 h2 hcons hfree⟩
    · rw [← List.length_map (f := Step.face), decode_face]
      exact length_eq_of_nodup h2 hlt hall
    · intro f hf
      rw [decode_face]
      exact List.count_eq_one_of_mem h2 (hall f (List.mem_range.mp hf))
    · intro s' hs' m hm hb
      rw [← hbox] at hb
      exact boxOf_pair hv (fun s'' hs'' => ⟨(h1 s'' hs'').1, (h1 s'' hs'').2.1,
        (h1 s'' hs'').2.2.1⟩) h2 hs' hm hb

theorem checkTrailsFrom_sound (L : Layout) (B : Nat) :
    ∀ (ts : List (List PStep)) (j0 : Nat), checkTrailsFrom L B j0 ts = true →
      ∀ j < ts.length, checkTrail L (field B (j0 + j) (L.faces * L.width)) (ts.getD j []) = true
  | [], _, _, j, hj => by simp at hj
  | t :: ts, j0, h, j, hj => by
    simp only [checkTrailsFrom, Bool.and_eq_true] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have := checkTrailsFrom_sound L B ts (j0 + 1) h.2 j (by simpa using hj)
      rw [show j0 + (j + 1) = j0 + 1 + j by omega]
      simpa using this

theorem forcedCorner_relabel {c : List Nat} {p : Nat} (hp : p < c.length) {M : Model}
    (h : cornerAt c.length p M = true) :
    forcedCorner c (Model.relabel (c.getD · 0) M) (c.getD p 0) = true := by
  simp only [cornerAt, Bool.and_eq_true, List.contains_iff_mem] at h
  unfold forcedCorner
  rw [List.any_eq_true]
  refine ⟨p, List.mem_range.mpr hp, ?_⟩
  simp only [Model.relabel, beq_self_eq_true, Bool.true_and, Bool.and_eq_true,
    List.contains_iff_mem, List.mem_map]
  exact ⟨⟨⟨p, h.1.1, rfl⟩, _, h.1.2, rfl⟩, _, h.2, rfl⟩

theorem cornerFieldOk_sound {e : Entry} (hv : LayoutValid e) {D f p : Nat} {a : Assignment}
    (ha : a ∈ assignments e.incidence) (hfit : Fits e.layout.width D a)
    (hf : f < e.layout.faces) (hp : p < e.layout.length f)
    (h : cornerFieldOk e.layout D f p = true) :
    forcedCorner (e.incidence.faces.getD f [])
      (selectedModel (modelTable e.incidence) a f) (e.layout.label f p) = true := by
  obtain ⟨hlen, hlt⟩ := admissible_facts hv ha
  have hfa : f < a.length := by omega
  obtain ⟨hcount, hw⟩ := hlt f hfa
  have hbit := hfit f hfa
  unfold cornerFieldOk at h
  rw [Nat.beq_eq] at h
  have h0 := congrArg (·.testBit (f * e.layout.width + a.getD f 0)) h
  simp only [testBit_diff, Nat.testBit_and, hbit, Nat.zero_testBit, Bool.true_and] at h0
  rw [(mem_fieldMask_iff hw).mpr rfl, Bool.true_and, Bool.not_eq_false', Nat.testBit_shiftLeft,
    Nat.add_sub_cancel_left] at h0
  simp only [ge_iff_le, Nat.le_add_right, decide_true, Bool.true_and] at h0
  have hk := hv.length f hf
  rw [hk] at hp h0
  rw [cornerTable_spec _ (by have := hv.length_le f hf; omega) _ hp] at h0
  obtain ⟨-, hm, hc⟩ := testBit_cornerBitsFrom _ _ _ 0 _ h0
  rw [Nat.sub_zero] at hm hc
  unfold selectedModel
  rw [modelTable_getD_faceCycle, getD_modelsFor_relabel (faceCycle_nodup hv.wellFormed _) hm,
    label_eq hv hf (by rw [hk]; exact hp)]
  exact forcedCorner_relabel hp hc

theorem two_le_length {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l)
    (hab : a ≠ b) : 2 ≤ l.length := by
  have hs : [a, b].Subperm l := by
    apply List.Nodup.subperm (by simp [hab])
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  simpa using hs.length_le

theorem checkTree_sound {e : Entry} (hv : LayoutValid e) (ht : checkTrails e = true) :
    ∀ (tree : MaskTree) (D : Nat) (a : Assignment), a ∈ assignments e.incidence →
      Fits e.layout.width D a → checkTree e D tree = true →
        NoncrossingCovered e.incidence e.rotations e.residuals a := by
  intro tree
  induction tree with
  | trail j =>
    intro D a ha hfit h
    simp only [checkTree, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨hj, hsub⟩ := h
    rw [hv.trails] at hj
    have hc := checkTrailsFrom_sound _ _ _ 0 ht j hj
    rw [Nat.zero_add] at hc
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := checkTrail_sound hv hc
    obtain ⟨hlen, hlt⟩ := admissible_facts hv ha
    refine Or.inl ⟨_, ⟨h1, h2, ?_, h4⟩, hv.rotations, h6⟩
    intro s hs
    obtain ⟨hf, hne, hin, hout⟩ := h3 s hs
    refine ⟨hf, hne, hin, hout, ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
    have hfa : p.face < a.length := by rw [hlen, hv.faces]; exact hf
    have hbit := hfit p.face hfa
    rw [← hsub, Nat.testBit_and] at hbit
    exact h5 p hp _ (hlt p.face hfa).2 (Bool.and_eq_true_iff.mp hbit).2
  | hull b =>
    intro D a ha hfit h
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hlen, hlt⟩ := admissible_facts hv ha
    have := fits_singleton h.1 rfl hlen (fun g hg => (hlt g hg).2) hfit
    subst this
    exact Or.inr (Or.inl h.2)
  | residual b =>
    intro D a ha hfit h
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hlen, hlt⟩ := admissible_facts hv ha
    have := fits_singleton h.1 rfl hlen (fun g hg => (hlt g hg).2) hfit
    subst this
    exact Or.inr (Or.inr (Or.inr h.2))
  | corner f p h q =>
    intro D a ha hfit hc
    simp only [checkTree, cornerOk, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq,
      Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hf, hh⟩, hfh⟩, hp⟩, hq⟩, hlab⟩, hdeg⟩, hcf⟩, hch⟩ := hc
    have hfh : f ≠ h := by intro heq; simp [heq] at hfh
    have hcf' := cornerFieldOk_sound hv ha hfit hf hp hcf
    have hch' := cornerFieldOk_sound hv ha hfit hh hq hch
    rw [← hlab] at hch'
    have hF := hv.faces
    have hpk : p < (faceCycle e.incidence f).length := hv.length f hf ▸ hp
    have hvmem : e.layout.label f p ∈ e.incidence.faces.getD f [] := by
      rw [label_eq hv hf hp]
      exact getD_mem_of_lt hpk
    have hcyc : e.incidence.faces.getD f [] ∈ e.incidence.faces := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact List.getElem_mem _
    have hvV := (hv.wellFormed.1 _ hcyc).2.2 _ hvmem
    refine Or.inr (Or.inr (Or.inl ⟨⟨e.layout.label f p, hvV⟩, hdeg, ?_⟩))
    unfold cornerCount
    apply two_le_length (a := f) (b := h) _ _ hfh
    · simp only [List.mem_filter, List.mem_range]
      exact ⟨by omega, hcf'⟩
    · simp only [List.mem_filter, List.mem_range]
      exact ⟨by omega, hch'⟩
  | split f m yes no ihy ihn =>
    intro D a ha hfit h
    simp only [checkTree, Bool.and_eq_true] at h
    obtain ⟨hlen, hlt⟩ := admissible_facts hv ha
    rcases fits_split (fun g hg => (hlt g hg).2) hfit with hy | hn
    · exact ihy _ a ha hy h.1
    · exact ihn _ a ha hn h.2

/-- The conclusion of a catalogue entry. -/
def Entry.Covered (e : Entry) : Prop :=
  IsRotationSystem e.incidence e.rotations ∧
    ∀ a ∈ assignments e.incidence, NoncrossingCovered e.incidence e.rotations e.residuals a

theorem Entry.covered_of_checks (e : Entry) (hl : checkLayout e = true)
    (ht : checkTrails e = true) {tree : MaskTree}
    (hroot : checkTree e (initialDomain e.layout) tree = true) : e.Covered := by
  have hv := checkLayout_sound e hl
  exact ⟨hv.rotations, fun a ha => checkTree_sound hv ht tree _ a ha (fits_initial hv ha) hroot⟩

theorem Entry.wellFormed_of_checkLayout (e : Entry) (hl : checkLayout e = true) :
    e.incidence.WellFormed :=
  (checkLayout_sound e hl).wellFormed

end Ununfoldability.Vertex.Minima
