module

public import Ununfoldability.Vertex.Minima.Boundary
public import Ununfoldability.Vertex.Minima.DecisionCertificate

@[expose] public section

/-!
# Checked noninterlacing support trails

The cyclic order at an original vertex is certified directly from the original
face boundary cycles: two incident faces are consecutive exactly when they
share an original boundary edge through that vertex. Every incident face occurs
once. A trail supplies its actual consecutive-face transitions, and the checker
requires their endpoints to form a matching with no alternating pairs in this
cyclic order.

These are finite, explicit local conditions. This module does not assert the
existence of a noncrossing Euler trail for an arbitrary embedded graph, nor does
it identify these conditions with a topological cut of an embedded surface.
For the catalogue, independently checked transformed trails supply the local
condition directly, and the decision-tree soundness theorem retains it.
-/

namespace Ununfoldability.Vertex.Minima

abbrev VertexRotations := List (List Nat)

/-- Original face labels incident with a vertex, in their catalogue order. -/
def incidentFaces (g : Incidence) (v : Nat) : List Nat :=
  (List.range g.faces.length).filter fun f => (g.faces.getD f []).contains v

/-- The local face adjacency comes from an actual boundary edge through the
specified vertex, not from a selected support pair. -/
def SharesBoundaryEdgeAt (g : Incidence) (v f h : Nat) : Prop :=
  ∃ w ∈ List.range g.vertices, w ≠ v ∧
    orderedPair v w ∈ Incidence.boundaryEdges (g.faces.getD f []) ∧
    orderedPair v w ∈ Incidence.boundaryEdges (g.faces.getD h [])

instance (g : Incidence) (v f h : Nat) : Decidable (SharesBoundaryEdgeAt g v f h) := by
  unfold SharesBoundaryEdgeAt
  infer_instance

/-- A rotation lists the whole original vertex link exactly once and realizes
its full boundary-edge adjacency relation as a cycle. No extra adjacency is
silently discarded. Either orientation of the cycle is permitted. -/
def IsVertexRotation (g : Incidence) (v : Nat) (rotation : List Nat) : Prop :=
  v < g.vertices ∧ 3 ≤ rotation.length ∧ rotation.Nodup ∧
  rotation.Perm (incidentFaces g v) ∧
  (∀ f ∈ incidentFaces g v, ∀ h ∈ incidentFaces g v, f ≠ h →
    (orderedPair f h ∈ Incidence.boundaryEdges rotation ↔
      SharesBoundaryEdgeAt g v f h))

instance (g : Incidence) (v : Nat) (rotation : List Nat) :
    Decidable (IsVertexRotation g v rotation) := by
  unfold IsVertexRotation
  infer_instance

def IsRotationSystem (g : Incidence) (rotations : VertexRotations) : Prop :=
  rotations.length = g.vertices ∧
    ∀ v ∈ List.range g.vertices, IsVertexRotation g v (rotations.getD v [])

def checkRotationSystem (g : Incidence) (rotations : VertexRotations) : Bool :=
  decide (rotations.length = g.vertices) &&
    (List.range g.vertices).all fun v => decide (IsVertexRotation g v (rotations.getD v []))

theorem checkRotationSystem_iff (g : Incidence) (rotations : VertexRotations) :
    checkRotationSystem g rotations = true ↔ IsRotationSystem g rotations := by
  simp [checkRotationSystem, IsRotationSystem, List.all_eq_true]

theorem IsVertexRotation.mem_iff {g : Incidence} {v f : Nat} {rotation : List Nat}
    (h : IsVertexRotation g v rotation) :
    f ∈ rotation ↔ f < g.faces.length ∧ v ∈ g.faces.getD f [] := by
  rw [h.2.2.2.1.mem_iff]
  simp [incidentFaces]

theorem IsVertexRotation.adjacency_iff {g : Incidence} {v f h : Nat}
    {rotation : List Nat} (hr : IsVertexRotation g v rotation)
    (hf : f ∈ rotation) (hh : h ∈ rotation) (hne : f ≠ h) :
    orderedPair f h ∈ Incidence.boundaryEdges rotation ↔
      SharesBoundaryEdgeAt g v f h :=
  hr.2.2.2.2 f (hr.2.2.2.1.mem_iff.mp hf) h (hr.2.2.2.1.mem_iff.mp hh) hne

/-- The actual transitions between consecutive steps, retaining the common
original vertex and forgetting the orientation of the two face labels. -/
def transitionsAt (v : Nat) : Trail → List Pair
  | [] => []
  | [_] => []
  | s :: t :: rest =>
    if s.exit = v ∧ t.entry = v then
      orderedPair s.face t.face :: transitionsAt v (t :: rest)
    else transitionsAt v (t :: rest)

/-- Alternation of two pairs of distinct positions in a cyclic order. Taking
the smaller endpoint of each chord makes this independent of chord direction. -/
def PositionsAlternate (a b c d : Nat) : Prop :=
  (min a b < min c d ∧ min c d < max a b ∧ max a b < max c d) ∨
  (min c d < min a b ∧ min a b < max c d ∧ max c d < max a b)

instance (a b c d : Nat) : Decidable (PositionsAlternate a b c d) := by
  unfold PositionsAlternate
  infer_instance

def ChordsInterlace (rotation : List Nat) (first second : Pair) : Prop :=
  PositionsAlternate (rotation.idxOf first.1) (rotation.idxOf first.2)
    (rotation.idxOf second.1) (rotation.idxOf second.2)

instance (rotation : List Nat) (first second : Pair) :
    Decidable (ChordsInterlace rotation first second) := by
  unfold ChordsInterlace
  infer_instance

theorem PositionsAlternate.symm {a b c d : Nat} :
    PositionsAlternate a b c d ↔ PositionsAlternate c d a b := by
  exact or_comm

theorem PositionsAlternate.swap_left {a b c d : Nat} :
    PositionsAlternate a b c d ↔ PositionsAlternate b a c d := by
  simp only [PositionsAlternate, Nat.min_comm a b, Nat.max_comm a b]

theorem PositionsAlternate.swap_right {a b c d : Nat} :
    PositionsAlternate a b c d ↔ PositionsAlternate a b d c := by
  simp only [PositionsAlternate, Nat.min_comm c d, Nat.max_comm c d]

def transitionEndpoints (chords : List Pair) : List Nat :=
  chords.flatMap fun p => [p.1, p.2]

/-- A matching of distinct incident faces, with no two transitions alternating
around the original vertex link. Unused terminal halfedges need no pairing. -/
def LocalNoninterlacing (rotation : List Nat) (chords : List Pair) : Prop :=
  (∀ p ∈ chords, p.1 ≠ p.2 ∧ p.1 ∈ rotation ∧ p.2 ∈ rotation) ∧
  (transitionEndpoints chords).Nodup ∧
  ∀ p ∈ chords, ∀ q ∈ chords, ¬ChordsInterlace rotation p q

def checkLocalNoninterlacing (rotation : List Nat) (chords : List Pair) : Bool :=
  chords.all (fun p => decide (p.1 ≠ p.2) &&
    decide (p.1 ∈ rotation) && decide (p.2 ∈ rotation)) &&
  decide (transitionEndpoints chords).Nodup &&
  chords.all (fun p => chords.all fun q => decide (¬ChordsInterlace rotation p q))

theorem checkLocalNoninterlacing_iff (rotation : List Nat) (chords : List Pair) :
    checkLocalNoninterlacing rotation chords = true ↔
      LocalNoninterlacing rotation chords := by
  simp [checkLocalNoninterlacing, LocalNoninterlacing, List.all_eq_true, and_assoc]

def NoninterlacingTrail (rotations : VertexRotations) (t : Trail) : Prop :=
  ∀ v ∈ List.range rotations.length,
    LocalNoninterlacing (rotations.getD v []) (transitionsAt v t)

def checkNoninterlacingTrail (rotations : VertexRotations) (t : Trail) : Bool :=
  (List.range rotations.length).all fun v =>
    checkLocalNoninterlacing (rotations.getD v []) (transitionsAt v t)

theorem checkNoninterlacingTrail_iff (rotations : VertexRotations) (t : Trail) :
    checkNoninterlacingTrail rotations t = true ↔ NoninterlacingTrail rotations t := by
  simp [checkNoninterlacingTrail, NoninterlacingTrail, List.all_eq_true,
    checkLocalNoninterlacing_iff]

/-- Rotation validity and noninterlacing are independent of the assignment;
they are checked once for the stored family of support witnesses. -/
def checkNoncrossingWitnesses (g : Incidence) (rotations : VertexRotations)
    (trails : Array Trail) : Bool :=
  checkRotationSystem g rotations &&
    trails.toList.all (checkNoninterlacingTrail rotations)

theorem checkNoncrossingWitnesses_iff (g : Incidence) (rotations : VertexRotations)
    (trails : Array Trail) :
    checkNoncrossingWitnesses g rotations trails = true ↔
      IsRotationSystem g rotations ∧
      ∀ j ∈ List.range trails.size, NoninterlacingTrail rotations (trails.getD j []) := by
  rw [checkNoncrossingWitnesses, Bool.and_eq_true_iff, checkRotationSystem_iff]
  apply and_congr_right
  intro _
  rw [List.all_eq_true]
  constructor
  · intro h j hj
    have hj' : j < trails.toList.length := by simpa using List.mem_range.mp hj
    have hn := (checkNoninterlacingTrail_iff rotations _).mp
      (h _ (List.getElem_mem hj'))
    simpa only [Array.getElem_toList, Array.getElem_eq_getD ([] : Trail)] using hn
  · intro h t ht
    obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp ht
    have hj' : j < trails.size := by simpa using hj
    apply (checkNoninterlacingTrail_iff rotations t).mpr
    rw [← heq]
    simpa only [Array.getElem_toList, Array.getElem_eq_getD ([] : Trail)] using
      h j (List.mem_range.mpr hj')

def IsNoncrossingSupportTrail (g : Incidence) (table : List (List Model))
    (a : Assignment) (rotations : VertexRotations) (t : Trail) : Prop :=
  IsSupportTrail g table a t ∧ IsRotationSystem g rotations ∧ NoninterlacingTrail rotations t

theorem IsNoncrossingSupportTrail.no_alternation
    {g : Incidence} {table : List (List Model)} {a : Assignment}
    {rotations : VertexRotations} {t : Trail}
    (h : IsNoncrossingSupportTrail g table a rotations t)
    {v : Nat} (hv : v < g.vertices) {p q : Pair}
    (hp : p ∈ transitionsAt v t) (hq : q ∈ transitionsAt v t) :
    ¬ChordsInterlace (rotations.getD v []) p q := by
  have hv' : v ∈ List.range rotations.length := by
    simpa only [List.mem_range, h.2.1.1] using hv
  exact (h.2.2 v hv').2.2 p hp q hq

/-- The per-face unordered pair is exactly what is preserved when a portion
of a support trail is reversed during a finite uncrossing search. -/
def facePairs (t : Trail) : List (Nat × Pair) :=
  t.map fun s => (s.face, orderedPair s.entry s.exit)

def SameFacePairs (first second : Trail) : Prop :=
  (facePairs first).Perm (facePairs second)

theorem supportTrail_of_sameFacePairs {g : Incidence} {table : List (List Model)}
    {a : Assignment} {first second : Trail} (h : IsSupportTrail g table a first)
    (hshape : TrailShape g second) (hpairs : SameFacePairs first second) :
    IsSupportTrail g table a second := by
  refine ⟨hshape.1, hshape.2.1, ?_, hshape.2.2.2⟩
  intro s hs
  have hmem : (s.face, orderedPair s.entry s.exit) ∈ facePairs first :=
    hpairs.mem_iff.mpr (List.mem_map.mpr ⟨s, hs, rfl⟩)
  obtain ⟨q, hq, heq⟩ := List.mem_map.mp hmem
  obtain ⟨hface, hpair⟩ := Prod.mk.inj heq
  have hchosen := (h.2.2.1 q hq).2.2.2.2
  rw [hface, hpair] at hchosen
  exact ⟨(hshape.2.2.1 s hs).1, (hshape.2.2.1 s hs).2.1,
    (hshape.2.2.1 s hs).2.2.1, (hshape.2.2.1 s hs).2.2.2, hchosen⟩

theorem boxTrailValid_of_sameFacePairs {g : Incidence} {table : List (List Model)}
    {box : Box} {first second : Trail} (h : BoxTrailValid g table first box)
    (hshape : TrailShape g second) (hpairs : SameFacePairs first second) :
    BoxTrailValid g table second box := by
  refine ⟨hshape, h.2.1, h.2.2.1, ?_⟩
  intro s hs j hj
  have hmem : (s.face, orderedPair s.entry s.exit) ∈ facePairs first :=
    hpairs.mem_iff.mpr (List.mem_map.mpr ⟨s, hs, rfl⟩)
  obtain ⟨q, hq, heq⟩ := List.mem_map.mp hmem
  obtain ⟨hface, hpair⟩ := Prod.mk.inj heq
  have hchosen := h.2.2.2 q hq
  rw [hface, hpair] at hchosen
  exact hchosen j hj

/-- The original coverage disjunction, retaining a property of the particular
stored trail selected by the replay instead of discarding that witness. -/
def CoveredWith (g : Incidence) (residuals : List Assignment)
    (a : Assignment) (P : Trail → Prop) : Prop :=
  (∃ t, IsSupportTrail g (modelTable g) a t ∧ P t) ∨
    HullExcluded g (modelTable g) a ∨ CubicCornerExcluded g (modelTable g) a ∨
    a ∈ residuals

theorem checkDecision_sound_with (e : Entry)
    (hw : checkWitnesses e.incidence (modelTable e.incidence) e.trails e.boxes = true)
    (hl : LookupTree.checkAgreement e.boxLookup e.boxes e.trails.size [] = true)
    (P : Trail → Prop) (hp : ∀ j < e.trails.size, P (e.trails.getD j []))
    (tree : Decision) (domain : Box) (a : Assignment)
    (hlen : domain.length = e.incidence.faces.length)
    (ha : Fits a domain) (h : checkDecision e domain tree = true) :
    CoveredWith e.incidence e.residuals a P := by
  induction tree generalizing domain a with
  | empty => exact False.elim (fits_no_empty ha (of_decide_eq_true h))
  | trail j =>
    have hh := Bool.and_eq_true_iff.mp h
    have hj : j < e.trails.size := of_decide_eq_true hh.1
    have hget := LookupTree.checkAgreement_sound e.boxLookup e.boxes e.trails.size [] hl j hj
    have hsub : checkDomainSubset domain (e.boxes.getD j []) = true := by
      simpa only [hget] using hh.2
    exact Or.inl ⟨e.trails.getD j [],
      supportTrail_of_box e.incidence (modelTable e.incidence) a
        (e.trails.getD j []) (e.boxes.getD j [])
        (checkWitnesses_sound e.incidence (modelTable e.incidence) e.trails e.boxes hw j hj)
        (fits_subset ha hlen ((checkDomainSubset_iff domain (e.boxes.getD j [])).mp hsub)),
      hp j hj⟩
  | hull =>
    have hh := Bool.and_eq_true_iff.mp h
    have heq := fits_unique_of_singletons ha ((checkSingletons_iff domain).mp hh.1)
    rw [heq]
    exact Or.inr (Or.inl (of_decide_eq_true hh.2))
  | corner =>
    have hh := Bool.and_eq_true_iff.mp h
    have heq := fits_unique_of_singletons ha ((checkSingletons_iff domain).mp hh.1)
    rw [heq]
    exact Or.inr (Or.inr (Or.inl (of_decide_eq_true hh.2)))
  | residual =>
    have hh := Bool.and_eq_true_iff.mp h
    have heq := fits_unique_of_singletons ha ((checkSingletons_iff domain).mp hh.1)
    rw [heq]
    exact Or.inr (Or.inr (Or.inr (of_decide_eq_true hh.2)))
  | branch f j yes no ihyes ihno =>
    have hh := Bool.and_eq_true_iff.mp h
    have hh' := Bool.and_eq_true_iff.mp hh.1
    rcases fits_split ha f j with hyes | hno
    · exact ihyes (domain.set f [j]) a (by simpa using hlen) hyes hh'.2
    · exact ihno (domain.set f ((domain.getD f []).erase j)) a
        (by simpa using hlen) hno hh.2
  | split f choices yes no ihyes ihno =>
    have hh := Bool.and_eq_true_iff.mp h
    have hh' := Bool.and_eq_true_iff.mp hh.1
    rcases fits_set_filter_split ha f choices.contains with hyes | hno
    · exact ihyes (domain.set f ((domain.getD f []).filter choices.contains)) a
        (by simpa using hlen) hyes hh'.2
    · exact ihno (domain.set f ((domain.getD f []).filter (fun j => !choices.contains j))) a
        (by simpa using hlen) hno hh.2

theorem checkTreeEntry_sound_with (e : Entry) (h : checkTreeEntry e = true)
    (P : Trail → Prop) (hp : ∀ j < e.trails.size, P (e.trails.getD j []))
    (a : Assignment) (ha : a ∈ assignments e.incidence) :
    CoveredWith e.incidence e.residuals a P := by
  have hh := Bool.and_eq_true_iff.mp h
  have hh' := Bool.and_eq_true_iff.mp hh.2
  exact checkDecision_sound_with e hh.1 hh'.1 P hp e.tree (modelDomain e.incidence) a
    (by simp [modelDomain, modelTable])
    (fits_modelDomain ((mem_assignments e.incidence a).mp ha)) hh'.2

def NoncrossingCovered (g : Incidence) (rotations : VertexRotations)
    (residuals : List Assignment) (a : Assignment) : Prop :=
  (∃ t, IsNoncrossingSupportTrail g (modelTable g) a rotations t) ∨
    HullExcluded g (modelTable g) a ∨ CubicCornerExcluded g (modelTable g) a ∨
    a ∈ residuals

/-- Concrete noninterlacing witnesses are retained through the complete
decision-tree coverage proof. This does not infer a property of an arbitrary
trail from the weaker existential `HasSupportTrail`. -/
theorem checkTreeEntry_noncrossing_sound (e : Entry) (rotations : VertexRotations)
    (h : checkTreeEntry e = true)
    (hnc : checkNoncrossingWitnesses e.incidence rotations e.trails = true)
    (a : Assignment) (ha : a ∈ assignments e.incidence) :
    NoncrossingCovered e.incidence rotations e.residuals a := by
  have hr := (checkNoncrossingWitnesses_iff e.incidence rotations e.trails).mp hnc
  exact checkTreeEntry_sound_with e h
    (fun t => IsRotationSystem e.incidence rotations ∧ NoninterlacingTrail rotations t)
    (fun j hj => ⟨hr.1, hr.2 j (List.mem_range.mpr hj)⟩) a ha

end Ununfoldability.Vertex.Minima
