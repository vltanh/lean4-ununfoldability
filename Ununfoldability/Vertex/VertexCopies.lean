module

public import Ununfoldability.Vertex.CertifiedPlacement
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Quot

@[expose] public section

noncomputable section

/-!
# Vertex copies for a support trail

Every original face corner is retained. Only an exit corner and the entry
corner of the next face are identified. Because the two ports on each face
are distinct, these identifications form a matching: every resulting copy
contains either one corner or exactly two corners. In particular, taking the
equivalence closure adds no longer chains of identifications.

The quotient retains the original vertex label, embeds the corners of each
intact face injectively, and receives the corner positions of every rigid
trail placement. Its nontrivial classes inherit the checked noninterlacing
condition in each original vertex link.

This is the finite vertex-copy construction. It does not identify a quotient
of entire face disks with a cut of an embedded polyhedral sphere. That
geometric/topological interpretation remains a separate obligation.

This source is an uncompiled draft.
-/

namespace Ununfoldability.Vertex.Minima

/-- An occurrence of an original vertex on one original face, indexed in
trail order. The membership proof keeps non-port corners as well. -/
structure TrailCorner (g : Incidence) (t : Trail) where
  position : Fin t.length
  vertex : Nat
  on_face : vertex ∈ g.faces.getD (t.get position).face []

@[ext] theorem TrailCorner.ext {g : Incidence} {t : Trail}
    {c d : TrailCorner g t} (hp : c.position = d.position)
    (hv : c.vertex = d.vertex) : c = d := by
  cases c
  cases d
  cases hp
  cases hv
  rfl

/-- One designated identification, oriented in increasing trail order. -/
def CornerHinge {g : Incidence} {t : Trail}
    (c d : TrailCorner g t) : Prop :=
  c.position.val + 1 = d.position.val ∧
  c.vertex = (t.get c.position).exit ∧
  d.vertex = (t.get d.position).entry

/-- The unoriented version of a designated identification. -/
def CornerAdjacent {g : Incidence} {t : Trail}
    (c d : TrailCorner g t) : Prop :=
  CornerHinge c d ∨ CornerHinge d c

theorem CornerAdjacent.symm {g : Incidence} {t : Trail}
    {c d : TrailCorner g t} (h : CornerAdjacent c d) : CornerAdjacent d c :=
  h.elim Or.inr Or.inl

theorem CornerHinge.ne {g : Incidence} {t : Trail}
    {c d : TrailCorner g t} (h : CornerHinge c d) : c ≠ d := by
  intro he
  subst d
  have hh := h.1
  omega

theorem CornerHinge.vertex_eq {g : Incidence} {table : List (List Model)}
    {a : Assignment} {t : Trail} (ht : IsSupportTrail g table a t)
    {c d : TrailCorner g t} (h : CornerHinge c d) : c.vertex = d.vertex := by
  rw [h.2.1, h.2.2]
  exact consecutive_get ht.2.2.2 c.position d.position h.1

theorem CornerAdjacent.vertex_eq {g : Incidence} {table : List (List Model)}
    {a : Assignment} {t : Trail} (ht : IsSupportTrail g table a t)
    {c d : TrailCorner g t} (h : CornerAdjacent c d) : c.vertex = d.vertex := by
  rcases h with h | h
  · exact CornerHinge.vertex_eq ht h
  · exact (CornerHinge.vertex_eq ht h).symm

theorem CornerHinge.target_unique {g : Incidence} {t : Trail}
    {c d e : TrailCorner g t} (hd : CornerHinge c d) (he : CornerHinge c e) :
    d = e := by
  have hp : d.position = e.position := Fin.ext (hd.1.symm.trans he.1)
  apply TrailCorner.ext hp
  rw [hd.2.2, he.2.2, hp]

theorem CornerHinge.source_unique {g : Incidence} {t : Trail}
    {c d e : TrailCorner g t} (hd : CornerHinge d c) (he : CornerHinge e c) :
    d = e := by
  have hp : d.position = e.position := by
    apply Fin.ext
    have hd' := hd.1
    have he' := he.1
    omega
  apply TrailCorner.ext hp
  rw [hd.2.1, he.2.1, hp]

/-- A corner cannot be an exit and an entry: the checker requires distinct
ports on the same intact face. Thus directed hinges cannot concatenate. -/
theorem CornerHinge.not_successive {g : Incidence} {table : List (List Model)}
    {a : Assignment} {t : Trail} (ht : IsSupportTrail g table a t)
    {c d e : TrailCorner g t} (hcd : CornerHinge c d) (hde : CornerHinge d e) :
    False := by
  have hne := (ht.2.2.1 (t.get d.position) (List.get_mem t d.position)).2.1
  exact hne (hcd.2.2.symm.trans hde.2.1)

/-- All designated identifications together form a matching. This uses the
checked distinct ports, without assuming the desired quotient structure. -/
theorem CornerAdjacent.neighbor_unique
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) {c d e : TrailCorner g t}
    (hd : CornerAdjacent c d) (he : CornerAdjacent c e) : d = e := by
  rcases hd with hd | hd <;> rcases he with he | he
  · exact hd.target_unique he
  · exact False.elim (CornerHinge.not_successive ht he hd)
  · exact False.elim (CornerHinge.not_successive ht hd he)
  · exact hd.source_unique he

/-- The relation obtained by retaining each isolated corner and gluing each
designated hinge. Its transitivity follows from the matching theorem. -/
def SameVertexCopy {g : Incidence} {t : Trail}
    (c d : TrailCorner g t) : Prop := c = d ∨ CornerAdjacent c d

theorem sameVertexCopy_equivalence
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) : Equivalence (@SameVertexCopy g t) := by
  refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
  · intro c d h
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · intro c d e hcd hde
    rcases hcd with rfl | hcd
    · exact hde
    rcases hde with rfl | hde
    · exact Or.inr hcd
    exact Or.inl (CornerAdjacent.neighbor_unique ht hcd.symm hde)

/-- Minimality: this is exactly the equivalence relation generated by the
designated hinges, and adds no unrelated corner identifications. -/
theorem sameVertexCopy_le_equivalence
    {g : Incidence} {t : Trail} {r : TrailCorner g t → TrailCorner g t → Prop}
    (hr : Equivalence r) (hhinge : ∀ c d, CornerHinge c d → r c d)
    {c d : TrailCorner g t} (h : SameVertexCopy c d) : r c d := by
  rcases h with rfl | h | h
  · exact hr.refl _
  · exact hhinge _ _ h
  · exact hr.symm (hhinge _ _ h)

def vertexCopySetoid {g : Incidence} {table : List (List Model)}
    {a : Assignment} {t : Trail} (ht : IsSupportTrail g table a t) :
    Setoid (TrailCorner g t) where
  r := SameVertexCopy
  iseqv := sameVertexCopy_equivalence ht

/-- The separate copies of all original vertices after the trail's hinge
identifications. There may be many copies with the same original label. -/
def VertexCopy {g : Incidence} {table : List (List Model)}
    {a : Assignment} {t : Trail} (ht : IsSupportTrail g table a t) :=
  Quotient (vertexCopySetoid ht)

def cornerCopy {g : Incidence} {table : List (List Model)}
    {a : Assignment} {t : Trail} (ht : IsSupportTrail g table a t)
    (c : TrailCorner g t) : VertexCopy ht :=
  Quotient.mk (vertexCopySetoid ht) c

theorem cornerCopy_eq_iff {g : Incidence} {table : List (List Model)}
    {a : Assignment} {t : Trail} (ht : IsSupportTrail g table a t)
    (c d : TrailCorner g t) :
    cornerCopy ht c = cornerCopy ht d ↔
      c = d ∨ CornerHinge c d ∨ CornerHinge d c := by
  exact Quotient.eq

theorem sameVertexCopy_vertex_eq
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) {c d : TrailCorner g t}
    (h : SameVertexCopy c d) : c.vertex = d.vertex := by
  rcases h with rfl | h
  · rfl
  · exact CornerAdjacent.vertex_eq ht h

/-- The original vertex label is well defined on the quotient. -/
def VertexCopy.originalVertex {g : Incidence} {table : List (List Model)}
    {a : Assignment} {t : Trail} (ht : IsSupportTrail g table a t) :
    VertexCopy ht → Nat :=
  Quotient.lift TrailCorner.vertex (fun _ _ h => sameVertexCopy_vertex_eq ht h)

@[simp] theorem VertexCopy.originalVertex_cornerCopy
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (c : TrailCorner g t) :
    VertexCopy.originalVertex ht (cornerCopy ht c) = c.vertex := rfl

/-- A class contains at most two distinct original corners. This states the
size bound without introducing any finite enumeration of quotient classes. -/
theorem vertexCopy_at_most_two
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) {c d e : TrailCorner g t}
    (hcd : cornerCopy ht c = cornerCopy ht d)
    (hce : cornerCopy ht c = cornerCopy ht e) : c = d ∨ c = e ∨ d = e := by
  rcases (cornerCopy_eq_iff ht c d).1 hcd with h | h
  · exact Or.inl h
  rcases (cornerCopy_eq_iff ht c e).1 hce with he | he
  · exact Or.inr (Or.inl he)
  exact Or.inr (Or.inr (CornerAdjacent.neighbor_unique ht h he))

/-- Two different corners of one original face are never glued. -/
theorem cornerCopy_injective_on_face
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) {c d : TrailCorner g t}
    (hf : trailFace ht c.position = trailFace ht d.position)
    (hc : cornerCopy ht c = cornerCopy ht d) : c = d := by
  apply TrailCorner.ext (trailFace_injective ht hf)
  exact congrArg (VertexCopy.originalVertex ht) hc

/-- The actual entry corner of a checked trail step. -/
def entryCorner {g : Incidence} {table : List (List Model)}
    {a : Assignment} {t : Trail} (ht : IsSupportTrail g table a t)
    (i : Fin t.length) : TrailCorner g t :=
  ⟨i, (t.get i).entry, (ht.2.2.1 (t.get i) (List.get_mem t i)).2.2.1⟩

/-- The actual exit corner of a checked trail step. -/
def exitCorner {g : Incidence} {table : List (List Model)}
    {a : Assignment} {t : Trail} (ht : IsSupportTrail g table a t)
    (i : Fin t.length) : TrailCorner g t :=
  ⟨i, (t.get i).exit, (ht.2.2.1 (t.get i) (List.get_mem t i)).2.2.2.1⟩

theorem entryCorner_ne_exitCorner
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (i : Fin t.length) :
    entryCorner ht i ≠ exitCorner ht i := by
  intro h
  exact (ht.2.2.1 (t.get i) (List.get_mem t i)).2.1
    (congrArg TrailCorner.vertex h)

/-- Every consecutive pair supplies its designated quotient identification;
the ports are original face corners, rather than added vertices. -/
theorem exitCorner_entryCorner_hinge
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (i j : Fin t.length)
    (hij : i.val + 1 = j.val) :
    CornerHinge (exitCorner ht i) (entryCorner ht j) :=
  ⟨hij, rfl, rfl⟩

theorem exitCorner_entryCorner_sameCopy
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (i j : Fin t.length)
    (hij : i.val + 1 = j.val) :
    cornerCopy ht (exitCorner ht i) = cornerCopy ht (entryCorner ht j) := by
  apply (cornerCopy_eq_iff ht _ _).2
  exact Or.inr (Or.inl (exitCorner_entryCorner_hinge ht i j hij))

/-- A used hinge class has exactly its two displayed corners. The matching
property rules out any third corner, even after equivalence closure. -/
theorem cornerCopy_eq_hinge_iff
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) {c d : TrailCorner g t}
    (hcd : CornerHinge c d) (e : TrailCorner g t) :
    cornerCopy ht c = cornerCopy ht e ↔ e = c ∨ e = d := by
  constructor
  · intro hce
    rcases (cornerCopy_eq_iff ht c e).1 hce with h | h
    · exact Or.inl h.symm
    · exact Or.inr
        (CornerAdjacent.neighbor_unique ht h (Or.inl hcd))
  · rintro (he | he)
    · rw [he]
    · rw [he]
      exact (cornerCopy_eq_iff ht c d).2 (Or.inr (Or.inl hcd))

/-- Corners not selected as either port remain singleton classes. They are
retained in the quotient, not silently omitted from the face boundary. -/
theorem cornerCopy_eq_of_nonport
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) {c d : TrailCorner g t}
    (hin : c.vertex ≠ (t.get c.position).entry)
    (hout : c.vertex ≠ (t.get c.position).exit)
    (hcopy : cornerCopy ht c = cornerCopy ht d) : c = d := by
  rcases (cornerCopy_eq_iff ht c d).1 hcopy with h | h | h
  · exact h
  · exact False.elim (hout h.2.1)
  · exact False.elim (hin h.2.2)

/-- The starting entry port is not attached back to the end of the trail. -/
theorem cornerCopy_eq_of_first_entry
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) {i : Fin t.length} (hi : i.val = 0)
    {d : TrailCorner g t}
    (hcopy : cornerCopy ht (entryCorner ht i) = cornerCopy ht d) :
    entryCorner ht i = d := by
  rcases (cornerCopy_eq_iff ht _ _).1 hcopy with h | h | h
  · exact h
  · exact False.elim
      ((ht.2.2.1 (t.get i) (List.get_mem t i)).2.1 h.2.1)
  · have hp := h.1
    change d.position.val + 1 = i.val at hp
    omega

/-- The final exit port is another singleton; no closing hinge is inserted. -/
theorem cornerCopy_eq_of_last_exit
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) {i : Fin t.length}
    (hi : i.val + 1 = t.length) {d : TrailCorner g t}
    (hcopy : cornerCopy ht (exitCorner ht i) = cornerCopy ht d) :
    exitCorner ht i = d := by
  rcases (cornerCopy_eq_iff ht _ _).1 hcopy with h | h | h
  · exact h
  · have hp := h.1
    change i.val + 1 = d.position.val at hp
    have hd := d.position.isLt
    omega
  · exact False.elim
      ((ht.2.2.1 (t.get i) (List.get_mem t i)).2.1 h.2.2.symm)

/-- Any corner-valued data agreeing at the designated hinges descend to
the quotient. The matching theorem supplies all the required identifications. -/
def VertexCopy.lift {g : Incidence} {table : List (List Model)}
    {a : Assignment} {t : Trail} (ht : IsSupportTrail g table a t)
    {X : Sort*} (f : TrailCorner g t → X)
    (hf : ∀ c d, CornerHinge c d → f c = f d) : VertexCopy ht → X :=
  Quotient.lift f (by
    intro c d h
    rcases h with rfl | h | h
    · rfl
    · exact hf c d h
    · exact (hf d c h).symm)

@[simp] theorem VertexCopy.lift_cornerCopy
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) {X : Sort*} (f : TrailCorner g t → X)
    (hf : ∀ c d, CornerHinge c d → f c = f d) (c : TrailCorner g t) :
    VertexCopy.lift ht f hf (cornerCopy ht c) = f c := rfl

/-- No extra choice of values on copies is possible once corner values are
specified. Together with `VertexCopy.lift`, this is the quotient's universal
property for the exact hinge identifications. -/
theorem VertexCopy.lift_unique
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) {X : Sort*} (f : TrailCorner g t → X)
    (hf : ∀ c d, CornerHinge c d → f c = f d)
    (F : VertexCopy ht → X) (hF : ∀ c, F (cornerCopy ht c) = f c) :
    F = VertexCopy.lift ht f hf := by
  funext q
  refine Quotient.inductionOn q ?_
  intro c
  exact hF c

/-- The transition checker records each adjacent pair of positions having
the indicated exit and entry label. This proof reads the recursive checker
definition; no assumption connecting the checker to hinges is needed. -/
theorem transition_mem_of_getD (t : Trail) (v i : Nat)
    (hi : i + 1 < t.length)
    (hs : (t.getD i default).exit = v)
    (hu : (t.getD (i + 1) default).entry = v) :
    orderedPair (t.getD i default).face (t.getD (i + 1) default).face ∈
      transitionsAt v t := by
  induction t generalizing i with
  | nil => simp at hi
  | cons s tail ih =>
    cases tail with
    | nil => simp only [List.length_cons, List.length_nil] at hi; omega
    | cons u rest =>
      cases i with
      | zero =>
        have hs' : s.exit = v := by
          simpa [List.getD_eq_getElem?_getD] using hs
        have hu' : u.entry = v := by
          simpa [List.getD_eq_getElem?_getD] using hu
        simp [transitionsAt, hs', hu', List.getD_eq_getElem?_getD]
      | succ i =>
        have hi' : i + 1 < (u :: rest).length := by
          simp only [List.length_cons] at hi ⊢
          omega
        have hs' : ((u :: rest).getD i default).exit = v := by
          simpa [List.getD_eq_getElem?_getD] using hs
        have hu' : ((u :: rest).getD (i + 1) default).entry = v := by
          simpa [List.getD_eq_getElem?_getD, Nat.succ_eq_add_one,
            Nat.add_assoc] using hu
        have hm := ih i hi' hs' hu'
        have hm' : orderedPair ((u :: rest).getD i default).face
            ((u :: rest).getD (i + 1) default).face ∈
            transitionsAt v (s :: u :: rest) := by
          simp only [transitionsAt]
          split
          · exact List.mem_cons_of_mem _ hm
          · exact hm
        simpa [List.getD_eq_getElem?_getD, Nat.succ_eq_add_one,
          Nat.add_assoc] using hm'

/-- Conversely, each stored transition is made by an actual adjacent pair
of positions, with the recorded original vertex label at both ports. -/
theorem exists_index_of_mem_transitionsAt (t : Trail) (v : Nat) (p : Pair)
    (hp : p ∈ transitionsAt v t) :
    ∃ i, i + 1 < t.length ∧
      (t.getD i default).exit = v ∧
      (t.getD (i + 1) default).entry = v ∧
      orderedPair (t.getD i default).face (t.getD (i + 1) default).face = p := by
  induction t generalizing p with
  | nil => simp [transitionsAt] at hp
  | cons s tail ih =>
    cases tail with
    | nil => simp [transitionsAt] at hp
    | cons u rest =>
      have fromTail (htail : p ∈ transitionsAt v (u :: rest)) :
          ∃ i, i + 1 < (s :: u :: rest).length ∧
            ((s :: u :: rest).getD i default).exit = v ∧
            ((s :: u :: rest).getD (i + 1) default).entry = v ∧
            orderedPair ((s :: u :: rest).getD i default).face
              ((s :: u :: rest).getD (i + 1) default).face = p := by
        obtain ⟨i, hi, hsi, hui, hpi⟩ := ih p htail
        refine ⟨i + 1, ?_, ?_, ?_, ?_⟩
        · simp only [List.length_cons] at hi ⊢
          omega
        · simpa [List.getD_eq_getElem?_getD] using hsi
        · simpa [List.getD_eq_getElem?_getD, Nat.add_assoc] using hui
        · simpa [List.getD_eq_getElem?_getD, Nat.add_assoc] using hpi
      by_cases hports : s.exit = v ∧ u.entry = v
      · have hp' : p = orderedPair s.face u.face ∨
            p ∈ transitionsAt v (u :: rest) := by
          simpa only [transitionsAt, if_pos hports, List.mem_cons] using hp
        rcases hp' with hp' | hp'
        · refine ⟨0, by simp, ?_, ?_, ?_⟩
          · simpa [List.getD_eq_getElem?_getD] using hports.1
          · simpa [List.getD_eq_getElem?_getD] using hports.2
          · simpa [List.getD_eq_getElem?_getD] using hp'.symm
        · exact fromTail hp'
      · apply fromTail
        simpa only [transitionsAt, if_neg hports] using hp

/-- The chord of a pair of face corners in the original vertex link. -/
def cornerChord {g : Incidence} {t : Trail} (c d : TrailCorner g t) : Pair :=
  orderedPair (t.get c.position).face (t.get d.position).face

theorem cornerChord_comm {g : Incidence} {t : Trail} (c d : TrailCorner g t) :
    cornerChord c d = cornerChord d c := by
  exact Prod.ext (Nat.min_comm _ _) (Nat.max_comm _ _)

theorem CornerHinge.transition_mem
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) {c d : TrailCorner g t}
    (h : CornerHinge c d) : cornerChord c d ∈ transitionsAt c.vertex t := by
  have hs : (t.getD c.position.val default).exit = c.vertex := by
    rw [List.getD_eq_get t default c.position]
    exact h.2.1.symm
  have hu : (t.getD (c.position.val + 1) default).entry = c.vertex := by
    rw [h.1, List.getD_eq_get t default d.position]
    exact h.2.2.symm.trans (CornerHinge.vertex_eq ht h).symm
  have hm := transition_mem_of_getD t c.vertex c.position.val
    (by rw [h.1]; exact d.position.isLt) hs hu
  rw [List.getD_eq_get t default c.position, h.1,
    List.getD_eq_get t default d.position] at hm
  exact hm

theorem CornerAdjacent.transition_mem
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) {c d : TrailCorner g t}
    (h : CornerAdjacent c d) : cornerChord c d ∈ transitionsAt c.vertex t := by
  rcases h with h | h
  · exact CornerHinge.transition_mem ht h
  · have hm := CornerHinge.transition_mem ht h
    rw [CornerHinge.vertex_eq ht h, cornerChord_comm d c] at hm
    exact hm

/-- Exact agreement between the finite transition list and the oriented
hinges of the quotient. In particular, the checker neither invents extra
connections nor leaves a designated hinge unchecked. -/
theorem mem_transitionsAt_iff_cornerHinge
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (v : Nat) (p : Pair) :
    p ∈ transitionsAt v t ↔
      ∃ c d : TrailCorner g t,
        CornerHinge c d ∧ c.vertex = v ∧ cornerChord c d = p := by
  constructor
  · intro hp
    obtain ⟨k, hk, hs, hu, hp⟩ := exists_index_of_mem_transitionsAt t v p hp
    let i : Fin t.length := ⟨k, by omega⟩
    let j : Fin t.length := ⟨k + 1, hk⟩
    refine ⟨exitCorner ht i, entryCorner ht j,
      exitCorner_entryCorner_hinge ht i j rfl, ?_, ?_⟩
    · change (t.get i).exit = v
      simpa only [← List.getD_eq_get t default i] using hs
    · change orderedPair (t.get i).face (t.get j).face = p
      simpa only [← List.getD_eq_get t default i,
        ← List.getD_eq_get t default j] using hp
  · rintro ⟨c, d, hcd, hv, hp⟩
    have hm := CornerHinge.transition_mem ht hcd
    simpa only [hv, hp] using hm

/-- The actual nontrivial vertex-copy classes do not alternate in the
original checked link. This transfers the finite noninterlacing certificate
to the quotient, rather than assuming a separate correspondence. -/
theorem vertexCopy_classes_noninterlacing
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    {rotations : VertexRotations}
    (h : IsNoncrossingSupportTrail g table a rotations t)
    {c d e f : TrailCorner g t} (hv : c.vertex < g.vertices)
    (he : e.vertex = c.vertex) (hcd : c ≠ d) (hef : e ≠ f)
    (hc : cornerCopy h.1 c = cornerCopy h.1 d)
    (hf : cornerCopy h.1 e = cornerCopy h.1 f) :
    ¬ChordsInterlace (rotations.getD c.vertex []) (cornerChord c d) (cornerChord e f) := by
  have hc' : CornerAdjacent c d :=
    ((cornerCopy_eq_iff h.1 c d).1 hc).resolve_left hcd
  have hf' : CornerAdjacent e f :=
    ((cornerCopy_eq_iff h.1 e f).1 hf).resolve_left hef
  apply IsNoncrossingSupportTrail.no_alternation h hv
    (CornerAdjacent.transition_mem h.1 hc')
  simpa only [he] using CornerAdjacent.transition_mem h.1 hf'

/-- An original corner's position after placing its intact face. -/
def cornerPosition {g : Incidence} {table : List (List Model)}
    {a : Assignment} {t : Trail} (ht : IsSupportTrail g table a t)
    (geom : FaceGeometry g) (place : Fin t.length → Plane → Plane)
    (c : TrailCorner g t) : Plane :=
  place c.position (geom.vertex (trailFace ht c.position) c.vertex)

theorem cornerPosition_eq_of_hinge
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (geom : FaceGeometry g)
    {place : Fin t.length → Plane → Plane} (hp : IsRigidTrailPlacement ht geom place)
    {c d : TrailCorner g t} (h : CornerHinge c d) :
    cornerPosition ht geom place c = cornerPosition ht geom place d := by
  change place c.position (geom.vertex (trailFace ht c.position) c.vertex) =
    place d.position (geom.vertex (trailFace ht d.position) d.vertex)
  rw [h.2.1, h.2.2]
  exact (hp.2.1 c.position d.position h.1).2

theorem cornerPosition_eq_of_sameVertexCopy
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (geom : FaceGeometry g)
    {place : Fin t.length → Plane → Plane} (hp : IsRigidTrailPlacement ht geom place)
    {c d : TrailCorner g t} (h : SameVertexCopy c d) :
    cornerPosition ht geom place c = cornerPosition ht geom place d := by
  rcases h with rfl | h | h
  · rfl
  · exact cornerPosition_eq_of_hinge ht geom hp h
  · exact (cornerPosition_eq_of_hinge ht geom hp h).symm

/-- A rigid placement descends to the vertex-copy quotient. Different
quotient copies are allowed to touch in the plane, so injectivity of this map
is deliberately not asserted. -/
def VertexCopy.planarPosition
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (geom : FaceGeometry g)
    {place : Fin t.length → Plane → Plane} (hp : IsRigidTrailPlacement ht geom place) :
    VertexCopy ht → Plane :=
  Quotient.lift (cornerPosition ht geom place)
    (fun _ _ h => cornerPosition_eq_of_sameVertexCopy ht geom hp h)

@[simp] theorem VertexCopy.planarPosition_cornerCopy
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (geom : FaceGeometry g)
    {place : Fin t.length → Plane → Plane} (hp : IsRigidTrailPlacement ht geom place)
    (c : TrailCorner g t) :
    VertexCopy.planarPosition ht geom hp (cornerCopy ht c) =
      place c.position (geom.vertex (trailFace ht c.position) c.vertex) := rfl

/-- The connected strip construction, the exact hinge quotient, and its
checked local noninterlacing property in one conclusion. The quotient map is
constructed from the rigid placements; neither a placement nor a gluing
soundness hypothesis is supplied by the caller.

The conclusion describes all original corner copies and every intact planar
face. It still does not assert that the glued face space is homeomorphic to a
cut of an embedded sphere. -/
theorem supportTrail_connected_vertexCopy_placement
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    {rotations : VertexRotations}
    (h : IsNoncrossingSupportTrail g table a rotations t)
    (geom : FaceGeometry g) (hm : ModelsGeometricallySupported geom table a)
    (hn : 0 < g.faces.length) (hc : ∀ f, IsConnected (geom.region f)) :
    ∃ (place : Fin t.length → Plane → Plane) (copyPosition : VertexCopy h.1 → Plane),
      IsRigidTrailPlacement h.1 geom place ∧
      IsConnected (⋃ i, place i '' geom.region (trailFace h.1 i)) ∧
      (∀ c : TrailCorner g t, copyPosition (cornerCopy h.1 c) =
        place c.position (geom.vertex (trailFace h.1 c.position) c.vertex)) ∧
      (∀ c d : TrailCorner g t, cornerCopy h.1 c = cornerCopy h.1 d →
        c.vertex = d.vertex) ∧
      (∀ c d : TrailCorner g t,
        trailFace h.1 c.position = trailFace h.1 d.position →
        cornerCopy h.1 c = cornerCopy h.1 d → c = d) ∧
      (∀ c d e f : TrailCorner g t, c.vertex < g.vertices →
        e.vertex = c.vertex → c ≠ d → e ≠ f →
        cornerCopy h.1 c = cornerCopy h.1 d →
        cornerCopy h.1 e = cornerCopy h.1 f →
        ¬ChordsInterlace (rotations.getD c.vertex [])
          (cornerChord c d) (cornerChord e f)) := by
  obtain ⟨place, hp, hconnected⟩ :=
    supportTrail_connected_rigid_placement h.1 geom hm hn hc
  refine ⟨place, VertexCopy.planarPosition h.1 geom hp,
    hp, hconnected, ?_, ?_, ?_, ?_⟩
  · intro c
    rfl
  · intro c d hcd
    exact congrArg (VertexCopy.originalVertex h.1) hcd
  · intro c d hf hcd
    exact cornerCopy_injective_on_face h.1 hf hcd
  · intro c d e f hv he hcd hef hc' hf'
    exact vertexCopy_classes_noninterlacing h hv he hcd hef hc' hf'

end Ununfoldability.Vertex.Minima

end
