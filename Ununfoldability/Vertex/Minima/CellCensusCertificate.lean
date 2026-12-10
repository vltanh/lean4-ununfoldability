module

public import Ununfoldability.Vertex.Minima.CellComplex

@[expose] public section

/-! Finite, face-preserving deletion closure. Every graph edge is covered
by a checked target permutation or a checked separating cut. Neither an
external graph isomorphism test nor a flip-connectivity theorem is a proof
premise. Uncompiled draft. -/

namespace Ununfoldability.Vertex.Minima.CellComplex

inductive DeletionWitness where
  | target (index : Nat) (permutation : List Nat)
  | blocked (removed left : Finset Nat)
  deriving DecidableEq, Inhabited

abbrev Move := Edge × DeletionWitness

def MoveValid (maps : List Complex) (C : Complex) (move : Move) : Prop :=
  match move.2 with
  | .target i p => i < maps.length ∧
      ListIsomorphism C.vertices.card (delete C move.1) (maps.getD i default) p
  | .blocked removed left => Separation (delete C move.1) removed left

instance (maps : List Complex) (C : Complex) (move : Move) :
    Decidable (MoveValid maps C move) := by
  unfold MoveValid
  split <;> infer_instance

def MovesComplete (maps : List Complex) (C : Complex) (moves : List Move) : Prop :=
  ∀ e ∈ C.edges, ∃ move ∈ moves, move.1 = e ∧ MoveValid maps C move

instance (maps : List Complex) (C : Complex) (moves : List Move) :
    Decidable (MovesComplete maps C moves) := by
  unfold MovesComplete
  infer_instance

def Represented (maps : List Complex) (C : Complex) : Prop :=
  ∃ D ∈ maps, Isomorphic C D

theorem MovesComplete.closed {maps : List Complex} {C : Complex} {moves : List Move}
    (h : MovesComplete maps C moves) {D : Complex} (hd : DeletionStep C D) :
    Represented maps D := by
  obtain ⟨e, he, rfl, hc⟩ := hd
  obtain ⟨⟨a, w⟩, hm, heq, hvalid⟩ := h e he
  dsimp at heq
  subst a
  cases w with
  | target i p =>
    obtain ⟨hi, hiso⟩ := hvalid
    refine ⟨maps.getD i default, ?_, hiso.isomorphic⟩
    simpa only [List.getD_eq_getElem maps default hi] using
      (List.getElem_mem hi : maps[i] ∈ maps)
  | blocked removed left =>
    exact False.elim (not_threeConnected_of_separation hvalid hc)

def ClosedUnderDeletion (maps : List Complex) : Prop :=
  ∀ C ∈ maps, ∀ D, DeletionStep C D → Represented maps D

theorem Represented.deletion {maps : List Complex} (hclosed : ClosedUnderDeletion maps)
    {C D : Complex} (hC : Represented maps C) (hd : DeletionStep C D) :
    Represented maps D := by
  obtain ⟨Q, hQ, p, hp⟩ := hC
  have hstep := hd.rename p
  rw [hp] at hstep
  obtain ⟨R, hR, hiso⟩ := hclosed Q hQ (rename p D) hstep
  exact ⟨R, hR, Isomorphic.trans ⟨p, rfl⟩ hiso⟩

/-- Closure of the explicit finite census transports along any actual
sequence of admissible face merges from a represented triangulation. -/
theorem represented_of_deletion_path {maps : List Complex}
    (hclosed : ClosedUnderDeletion maps) {T C : Complex}
    (hT : Represented maps T) (hpath : Relation.ReflTransGen DeletionStep T C) :
    Represented maps C := by
  induction hpath with
  | refl => exact hT
  | tail _ hstep ih => exact ih.deletion hclosed hstep

abbrev Attachment := Nat × Nat × List Nat

def AttachmentValid (source target : List Complex) (a : Attachment) : Prop :=
  a.1 < source.length ∧ a.2.1 < target.length ∧
    ListIsomorphism (source.getD a.1 default).vertices.card
      (source.getD a.1 default) (target.getD a.2.1 default) a.2.2

instance (source target : List Complex) (a : Attachment) :
    Decidable (AttachmentValid source target a) := by
  unfold AttachmentValid
  infer_instance

theorem attachment_represented {source target : List Complex}
    {book : List Attachment}
    (hindices : book.map Prod.fst = List.range source.length)
    (hvalid : ∀ a ∈ book, AttachmentValid source target a)
    {C : Complex} (hC : C ∈ source) : Represented target C := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hC
  have hget : source.getD i.val default = C := (List.getD_eq_get source default i).trans hi
  have himem : i.val ∈ book.map Prod.fst := by
    rw [hindices]
    exact List.mem_range.mpr i.isLt
  obtain ⟨a, ha, heq⟩ := List.mem_map.mp himem
  obtain ⟨_, ht, hiso⟩ := hvalid a ha
  have hiso' := hiso.isomorphic
  rw [heq, hget] at hiso'
  refine ⟨target.getD a.2.1 default, ?_, hiso'⟩
  simpa only [List.getD_eq_getElem target default ht] using (List.getElem_mem ht)

theorem Represented.transfer {first second : List Complex}
    (h : ∀ D ∈ first, Represented second D) {C : Complex}
    (hC : Represented first C) : Represented second C := by
  obtain ⟨D, hD, hi⟩ := hC
  obtain ⟨E, hE, hj⟩ := h D hD
  exact ⟨E, hE, hi.trans hj⟩

end Ununfoldability.Vertex.Minima.CellComplex
