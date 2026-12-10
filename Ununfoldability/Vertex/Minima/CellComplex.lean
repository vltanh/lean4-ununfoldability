module

public import Ununfoldability.Vertex.PolyhedralSurface
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Finset.Union
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-! Unoriented cell codes retain every original face boundary. Adjacent
faces merge by removing their common edge from their union. Permutations
act on all levels, so this operation is natural under relabeling. These
codes are only a census interface; geometric faces remain intact in the
unfolding theorem. Uncompiled draft. -/

namespace Ununfoldability.Vertex.Minima.CellComplex

abbrev Edge := Finset Nat
abbrev Face := Finset Edge

@[ext] structure Complex where
  vertices : Finset Nat
  edges : Finset Edge
  faces : Finset Face
  deriving Inhabited

instance : DecidableEq Complex := fun C D =>
  decidable_of_iff (C.vertices = D.vertices ∧ C.edges = D.edges ∧ C.faces = D.faces)
    ⟨fun h => Complex.ext h.1 h.2.1 h.2.2, fun h => h ▸ ⟨rfl, rfl, rfl⟩⟩

def pair (e : Pair) : Edge := {e.1, e.2}

def face (cycle : List Nat) : Face :=
  ((Incidence.boundaryEdges cycle).map pair).toFinset

def ofIncidence (g : Incidence) : Complex :=
  ⟨Finset.range g.vertices, (g.edges.map pair).toFinset, (g.faces.map face).toFinset⟩

def renameEdge (p : Nat → Nat) (e : Edge) : Edge := e.image p
def renameFace (p : Nat → Nat) (f : Face) : Face := f.image (renameEdge p)
def rename (p : Nat → Nat) (C : Complex) : Complex :=
  ⟨C.vertices.image p, C.edges.image (renameEdge p), C.faces.image (renameFace p)⟩

theorem renameEdge_injective {p : Nat → Nat} (hp : Function.Injective p) :
    Function.Injective (renameEdge p) := Finset.image_injective hp

theorem renameFace_injective {p : Nat → Nat} (hp : Function.Injective p) :
    Function.Injective (renameFace p) := Finset.image_injective (renameEdge_injective hp)

@[simp] theorem rename_id (C : Complex) : rename id C = C := by
  have hEdge : renameEdge id = id := funext fun _ => Finset.image_id
  have hFace : renameFace id = id := by
    funext f
    simp [renameFace, hEdge]
  apply Complex.ext <;> simp [rename, hEdge, hFace]

theorem rename_comp (p q : Nat → Nat) (C : Complex) :
    rename q (rename p C) = rename (q ∘ p) C := by
  have hEdge : renameEdge q ∘ renameEdge p = renameEdge (q ∘ p) := by
    funext e
    exact Finset.image_image
  have hFace : renameFace q ∘ renameFace p = renameFace (q ∘ p) := by
    funext f
    change (f.image (renameEdge p)).image (renameEdge q) = f.image (renameEdge (q ∘ p))
    rw [Finset.image_image, hEdge]
  apply Complex.ext <;> simp only [rename, Finset.image_image, ← Function.comp_def, hEdge, hFace]

def Isomorphic (C D : Complex) : Prop := ∃ p : Equiv.Perm Nat, rename p C = D

theorem Isomorphic.refl (C : Complex) : Isomorphic C C :=
  ⟨Equiv.refl _, rename_id C⟩

theorem Isomorphic.symm {C D : Complex} (h : Isomorphic C D) : Isomorphic D C := by
  obtain ⟨p, rfl⟩ := h
  refine ⟨p.symm, ?_⟩
  rw [rename_comp]
  have hp : (p.symm : Nat → Nat) ∘ p = id := funext p.symm_apply_apply
  rw [hp, rename_id]

theorem Isomorphic.trans {C D E : Complex} (h : Isomorphic C D)
    (k : Isomorphic D E) : Isomorphic C E := by
  obtain ⟨p, rfl⟩ := h
  obtain ⟨q, rfl⟩ := k
  exact ⟨p.trans q, (rename_comp p q C).symm⟩

def incident (C : Complex) (e : Edge) : Finset Face := C.faces.filter (e ∈ ·)

def delete (C : Complex) (e : Edge) : Complex :=
  ⟨C.vertices, C.edges.erase e,
    insert (((incident C e).biUnion id).erase e) (C.faces.filter (e ∉ ·))⟩

theorem mem_renameFace {p : Nat → Nat} (hp : Function.Injective p)
    (e : Edge) (f : Face) : renameEdge p e ∈ renameFace p f ↔ e ∈ f := by
  simp only [renameFace, Finset.mem_image]
  constructor
  · rintro ⟨d, hd, heq⟩
    simpa only [renameEdge_injective hp heq] using hd
  · intro he
    exact ⟨e, he, rfl⟩

theorem incident_rename {p : Nat → Nat} (hp : Function.Injective p)
    (C : Complex) (e : Edge) :
    incident (rename p C) (renameEdge p e) = (incident C e).image (renameFace p) := by
  simp only [incident, rename, Finset.filter_image, mem_renameFace hp]

/-- The face merge is independent of face orientations and of the order
chosen by a graph-isomorphism program. -/
theorem delete_rename {p : Nat → Nat} (hp : Function.Injective p)
    (C : Complex) (e : Edge) :
    delete (rename p C) (renameEdge p e) = rename p (delete C e) := by
  have he := renameEdge_injective hp
  apply Complex.ext
  · rfl
  · exact (Finset.image_erase he _ _).symm
  · have hmerged : (((incident (rename p C) (renameEdge p e)).biUnion id).erase (renameEdge p e)) =
        renameFace p (((incident C e).biUnion id).erase e) := by
      rw [incident_rename hp, Finset.image_biUnion]
      change ((incident C e).biUnion fun f => f.image (renameEdge p)).erase (renameEdge p e) =
        (((incident C e).biUnion id).erase e).image (renameEdge p)
      rw [Finset.image_erase he, Finset.biUnion_image]
      rfl
    change insert _ ((C.faces.image (renameFace p)).filter _) =
      (insert _ (C.faces.filter _)).image (renameFace p)
    rw [hmerged, Finset.image_insert, Finset.filter_image]
    simp only [mem_renameFace hp]

def AdjacentAway (C : Complex) (removed : Finset Nat) (u v : Nat) : Prop :=
  u ∈ C.vertices ∧ v ∈ C.vertices ∧ u ∉ removed ∧ v ∉ removed ∧ {u, v} ∈ C.edges

def ThreeConnected (C : Complex) : Prop :=
  4 ≤ C.vertices.card ∧ ∀ removed : Finset Nat, removed.card ≤ 2 →
    ∀ u ∈ C.vertices, u ∉ removed → ∀ v ∈ C.vertices, v ∉ removed →
      Relation.ReflTransGen (AdjacentAway C removed) u v

def Separation (C : Complex) (removed left : Finset Nat) : Prop :=
  removed.card ≤ 2 ∧ left.Nonempty ∧ left ⊆ SDiff.sdiff C.vertices removed ∧
  (SDiff.sdiff (SDiff.sdiff C.vertices removed) left).Nonempty ∧
  ∀ u ∈ left, ∀ v ∈ SDiff.sdiff (SDiff.sdiff C.vertices removed) left, {u, v} ∉ C.edges

instance (C : Complex) (removed left : Finset Nat) : Decidable (Separation C removed left) := by
  unfold Separation
  infer_instance

theorem not_threeConnected_of_separation {C : Complex} {removed left : Finset Nat}
    (h : Separation C removed left) : ¬ ThreeConnected C := by
  intro hc
  obtain ⟨u, hu⟩ := h.2.1
  obtain ⟨v, hv⟩ := h.2.2.2.1
  obtain ⟨huC, huR⟩ := Finset.mem_sdiff.mp (h.2.2.1 hu)
  obtain ⟨hvCR, hvL⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨hvC, hvR⟩ := Finset.mem_sdiff.mp hvCR
  have hp := hc.2 removed h.1 u huC huR v hvC hvR
  have hpreserve : ∀ z, Relation.ReflTransGen (AdjacentAway C removed) u z → z ∈ left := by
    intro z hz
    induction hz with
    | refl => exact hu
    | @tail z w path step ih =>
      by_contra hn
      have hw : w ∈ SDiff.sdiff (SDiff.sdiff C.vertices removed) left :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨step.2.1, step.2.2.2.1⟩, hn⟩
      exact h.2.2.2.2 z ih w hw step.2.2.2.2
  exact hvL (hpreserve v hp)

theorem threeConnected_rename {C : Complex} (h : ThreeConnected C)
    (p : Equiv.Perm Nat) : ThreeConnected (rename p C) := by
  refine ⟨?_, ?_⟩
  · simpa only [rename, Finset.card_image_of_injective _ p.injective] using h.1
  · intro removed hr u hu hur v hv hvr
    let removed' := removed.image p.symm
    have hr' : removed'.card ≤ 2 := by
      simpa only [removed', Finset.card_image_of_injective _ p.symm.injective] using hr
    have hu' : p.symm u ∈ C.vertices := by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
      simpa using hw
    have hv' : p.symm v ∈ C.vertices := by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      simpa using hw
    have hur' : p.symm u ∉ removed' := by simpa [removed'] using hur
    have hvr' : p.symm v ∉ removed' := by simpa [removed'] using hvr
    have hp := h.2 removed' hr' (p.symm u) hu' hur' (p.symm v) hv' hvr'
    have hmap : ∀ z, Relation.ReflTransGen (AdjacentAway C removed') (p.symm u) z →
        Relation.ReflTransGen (AdjacentAway (rename p C) removed) u (p z) := by
      intro z hz
      induction hz with
      | refl => simpa using (Relation.ReflTransGen.refl (a := u))
      | @tail a b path step ih =>
        apply ih.tail
        refine ⟨Finset.mem_image.mpr ⟨a, step.1, rfl⟩,
          Finset.mem_image.mpr ⟨b, step.2.1, rfl⟩, ?_, ?_, ?_⟩
        · intro ha
          exact step.2.2.1 (by simpa [removed'] using
            (Finset.mem_image_of_mem p.symm ha))
        · intro hb
          exact step.2.2.2.1 (by simpa [removed'] using
            (Finset.mem_image_of_mem p.symm hb))
        · exact Finset.mem_image.mpr ⟨{a, b}, step.2.2.2.2, by simp [renameEdge]⟩
    simpa using hmap (p.symm v) hp

def Bounded (C : Complex) : Prop :=
  (∀ e ∈ C.edges, e ⊆ C.vertices) ∧
    ∀ f ∈ C.faces, ∀ e ∈ f, e ⊆ C.vertices

instance (C : Complex) : Decidable (Bounded C) := by
  unfold Bounded
  infer_instance

theorem rename_congrOn {C : Complex} (hC : Bounded C)
    {p q : Nat → Nat} (heq : ∀ v ∈ C.vertices, p v = q v) : rename p C = rename q C := by
  have hedge : ∀ e, e ⊆ C.vertices → renameEdge p e = renameEdge q e := by
    intro e he
    exact Finset.image_congr (fun v hv => heq v (he hv))
  apply Complex.ext
  · exact Finset.image_congr heq
  · apply Finset.image_congr
    intro e he
    exact hedge e (hC.1 e he)
  · apply Finset.image_congr
    intro f hf
    apply Finset.image_congr
    intro e he
    exact hedge e (hC.2 f hf e he)

/-- The exact finite checks needed to turn a literal permutation into a
genuine isomorphism of the entire cell structure. -/
def ListIsomorphism (n : Nat) (C D : Complex) (p : List Nat) : Prop :=
  C.vertices = Finset.range n ∧ D.vertices = Finset.range n ∧
  p.Perm (List.range n) ∧ Bounded C ∧ rename (fun v => p.getD v 0) C = D

instance (n : Nat) (C D : Complex) (p : List Nat) : Decidable (ListIsomorphism n C D p) := by
  unfold ListIsomorphism
  infer_instance

theorem ListIsomorphism.isomorphic {n : Nat} {C D : Complex} {p : List Nat}
    (h : ListIsomorphism n C D p) : Isomorphic C D := by
  classical
  have hlength : p.length = n := by simpa using h.2.2.1.length_eq
  have hnodup : p.Nodup := h.2.2.1.nodup_iff.mpr (List.nodup_range (n := n))
  let f : Fin n → Nat := fun i => p.getD i.val 0
  have hf : Function.Injective f := by
    intro i j heq
    have hi : i.val < p.length := by omega
    have hj : j.val < p.length := by omega
    have hget : p.get ⟨i.val, hi⟩ = p.get ⟨j.val, hj⟩ := by
      simpa only [f, List.getD_eq_getElem p 0 hi, List.getD_eq_getElem p 0 hj,
        List.get_eq_getElem] using heq
    exact Fin.ext (congrArg (fun k : Fin p.length => k.val) (hnodup.injective_get hget))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun i : Fin n => i.val) f Fin.val_injective hf
  refine ⟨σ, ?_⟩
  calc
    rename σ C = rename (fun v => p.getD v 0) C :=
      rename_congrOn h.2.2.2.1 (by
        intro v hv
        have hv' : v < n := Finset.mem_range.mp (h.1 ▸ hv)
        exact hσ ⟨v, hv'⟩)
    _ = D := h.2.2.2.2

def DeletionStep (C D : Complex) : Prop :=
  ∃ e ∈ C.edges, D = delete C e ∧ ThreeConnected D

theorem DeletionStep.rename {C D : Complex} (h : DeletionStep C D)
    (p : Equiv.Perm Nat) : DeletionStep (rename p C) (rename p D) := by
  obtain ⟨e, he, rfl, hc⟩ := h
  refine ⟨renameEdge p e, Finset.mem_image.mpr ⟨e, he, rfl⟩,
    (delete_rename p.injective C e).symm, threeConnected_rename hc p⟩

end Ununfoldability.Vertex.Minima.CellComplex
