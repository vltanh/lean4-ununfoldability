module

public import Ununfoldability.Vertex.Minima.FanEdgeIncidence
public import Ununfoldability.Vertex.Minima.TriangulationCells

@[expose] public section

/-!
# Merging the triangles of one original face

The fan is merged in its original boundary order. Each step removes an
anchor diagonal, and its merged cell retains the exact prefix boundary.
Only the finite canonical polygons of lengths three through nine are
checked; an ambient permutation transports those identities to arbitrary
original vertex labels. No geometric polygon is subdivided here: these
are cell codes used by the incidence census. Uncompiled draft.
-/

namespace Ununfoldability.Vertex.Minima

theorem list_toFinset_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (l : List α) : (l.map f).toFinset = l.toFinset.image f := by
  ext x
  simp

namespace CellComplex

theorem pair_orderedPair (u v : Nat) : pair (orderedPair u v) = {u, v} := by
  rcases le_total u v with huv | hvu
  · simp [pair, orderedPair, min_eq_left huv, max_eq_right huv]
  · simp [pair, orderedPair, min_eq_right hvu, max_eq_left hvu, Finset.pair_comm]

theorem pair_renameEdge (σ : Equiv.Perm Nat) (e : Pair) :
    pair (Incidence.renameEdge σ e) = renameEdge σ (pair e) := by
  rw [Incidence.renameEdge, pair_orderedPair]
  simp [renameEdge, pair]

theorem face_map (σ : Equiv.Perm Nat) (cycle : List Nat) :
    face (cycle.map σ) = renameFace σ (face cycle) := by
  simp only [face, Incidence.boundaryEdges_map, list_toFinset_map,
    Finset.image_image, Function.comp_def, renameFace, pair_renameEdge]

/-- Connectivity is monotone when the vertex set is fixed and edges are
added. No properties of the face encoding enter this fact. -/
theorem ThreeConnected.mono {C D : Complex} (hC : ThreeConnected C)
    (hvertices : C.vertices = D.vertices) (hedges : C.edges ⊆ D.edges) :
    ThreeConnected D := by
  refine ⟨by simpa only [← hvertices] using hC.1, ?_⟩
  intro removed hr u hu hur v hv hvr
  have hp := hC.2 removed hr u (hvertices.symm ▸ hu) hur
    v (hvertices.symm ▸ hv) hvr
  apply Relation.ReflTransGen.mono _ u v hp
  intro a b hab
  exact ⟨hvertices ▸ hab.1, hvertices ▸ hab.2.1, hab.2.2.1,
    hab.2.2.2.1, hedges hab.2.2.2.2⟩

theorem threeConnected_ofIncidence {g : Incidence}
    (h : Ununfoldability.Vertex.ThreeConnected g) : ThreeConnected (ofIncidence g) := by
  refine ⟨by simpa only [ofIncidence, Finset.card_range] using h.1, ?_⟩
  intro removed hr u hu hur v hv hvr
  have hp := h.2 removed hr u (Finset.mem_range.mp hu) hur
    v (Finset.mem_range.mp hv) hvr
  apply Relation.ReflTransGen.mono _ u v hp
  intro a b hab
  refine ⟨Finset.mem_range.mpr hab.1, Finset.mem_range.mpr hab.2.1,
    hab.2.2.1, hab.2.2.2.1, ?_⟩
  exact List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨orderedPair a b, hab.2.2.2.2, pair_orderedPair a b⟩)

/-- A fixed context and a changing collection of cells share the same
ambient vertices. The context is allowed to contain their boundary edges. -/
def overlay (R L : Complex) : Complex :=
  ⟨R.vertices, R.edges ∪ L.edges, R.faces ∪ L.faces⟩

def FaceEdgesCovered (C : Complex) : Prop :=
  ∀ f ∈ C.faces, f ⊆ C.edges

theorem delete_overlay (R L : Complex) (e : Edge)
    (hR : FaceEdgesCovered R) (he : e ∉ R.edges) :
    delete (overlay R L) e = overlay R (delete L e) := by
  have hnot : ∀ f ∈ R.faces, e ∉ f := fun f hf hef => he (hR f hf hef)
  have hi : incident (overlay R L) e = incident L e := by
    ext f
    simp only [incident, overlay, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hf | hf, hef⟩
      · exact False.elim (hnot f hf hef)
      · exact ⟨hf, hef⟩
    · rintro ⟨hf, hef⟩
      exact ⟨Or.inr hf, hef⟩
  have hfilter : (R.faces ∪ L.faces).filter (e ∉ ·) =
      R.faces ∪ L.faces.filter (e ∉ ·) := by
    ext f
    by_cases hf : f ∈ R.faces
    · simp only [Finset.mem_filter, Finset.mem_union, hf, hnot f hf,
        true_or, true_and, not_false_eq_true]
    · simp only [Finset.mem_filter, Finset.mem_union, hf, false_or]
  apply Complex.ext
  · rfl
  · change (R.edges ∪ L.edges).erase e = R.edges ∪ L.edges.erase e
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem he]
  · change insert (((incident (overlay R L) e).biUnion id).erase e)
        ((R.faces ∪ L.faces).filter (e ∉ ·)) =
      R.faces ∪ insert (((incident L e).biUnion id).erase e)
        (L.faces.filter (e ∉ ·))
    rw [hi, hfilter, Finset.union_insert]

end CellComplex

namespace FanTriangulation

open Incidence

theorem faceList_map (σ : Equiv.Perm Nat) (cycle : List Nat) :
    faceList (cycle.map σ) = (faceList cycle).map (fun t => t.image σ) := by
  cases cycle with
  | nil => simp [faceList]
  | cons a rest => simp [faceList, chain_map]

/-- The first `k - 2` fan triangles have been merged into the first
`k` boundary vertices; the remaining fan triangles are intact cell codes. -/
def localFaces (cycle : List Nat) (k : Nat) : Finset CellComplex.Face :=
  insert (CellComplex.face (cycle.take k))
    (((faceList cycle).drop (k - 2)).map (fun t => t.powersetCard 2)).toFinset

def localComplex (cycle : List Nat) (k : Nat) : CellComplex.Complex :=
  ⟨cycle.toFinset, (localFaces cycle k).biUnion id, localFaces cycle k⟩

def wholeFace (cycle : List Nat) : CellComplex.Complex :=
  ⟨cycle.toFinset, CellComplex.face cycle, {CellComplex.face cycle}⟩

theorem localFaces_map (σ : Equiv.Perm Nat) (cycle : List Nat) (k : Nat) :
    localFaces (cycle.map σ) k =
      (localFaces cycle k).image (CellComplex.renameFace σ) := by
  simp only [localFaces, ← List.map_take, CellComplex.face_map, faceList_map,
    ← List.map_drop, list_toFinset_map, Finset.image_insert,
    Finset.image_image, Function.comp_def, CellComplex.renameFace,
    CellComplex.powersetCard_image_perm]
  rfl

theorem localComplex_map (σ : Equiv.Perm Nat) (cycle : List Nat) (k : Nat) :
    localComplex (cycle.map σ) k = CellComplex.rename σ (localComplex cycle k) := by
  apply CellComplex.Complex.ext
  · simp only [localComplex, CellComplex.rename, list_toFinset_map]
  · change (localFaces (cycle.map σ) k).biUnion id =
      ((localFaces cycle k).biUnion id).image (CellComplex.renameEdge σ)
    rw [localFaces_map]
    simp only [Finset.image_biUnion, Finset.biUnion_image, CellComplex.renameFace]
    rfl
  · exact localFaces_map σ cycle k

theorem wholeFace_map (σ : Equiv.Perm Nat) (cycle : List Nat) :
    wholeFace (cycle.map σ) = CellComplex.rename σ (wholeFace cycle) := by
  apply CellComplex.Complex.ext <;>
    simp only [wholeFace, CellComplex.rename, list_toFinset_map,
      CellComplex.face_map, Finset.image_singleton] <;> rfl

/-- A local cell merge only deletes a fresh original-face diagonal. -/
def FaceMergeStep (cycle : List Nat) (C D : CellComplex.Complex) : Prop :=
  ∃ u ∈ cycle, ∃ v ∈ cycle, u ≠ v ∧
    orderedPair u v ∉ boundaryEdges cycle ∧
    ({u, v} : CellComplex.Edge) ∈ C.edges ∧
    D = CellComplex.delete C {u, v}

theorem FaceMergeStep.rename {cycle : List Nat} {C D : CellComplex.Complex}
    (h : FaceMergeStep cycle C D) (σ : Equiv.Perm Nat) :
    FaceMergeStep (cycle.map σ) (CellComplex.rename σ C) (CellComplex.rename σ D) := by
  obtain ⟨u, hu, v, hv, huv, hboundary, hedge, rfl⟩ := h
  refine ⟨σ u, List.mem_map.mpr ⟨u, hu, rfl⟩,
    σ v, List.mem_map.mpr ⟨v, hv, rfl⟩,
    (fun h => huv (σ.injective h)), ?_, ?_, ?_⟩
  · intro hm
    have hp := List.count_pos_iff.mpr hm
    rw [boundary_count_map] at hp
    exact hboundary (List.count_pos_iff.mp hp)
  · exact Finset.mem_image.mpr ⟨{u, v}, hedge, by simp [CellComplex.renameEdge]⟩
  · simpa only [CellComplex.renameEdge, Finset.image_insert, Finset.image_singleton] using
      (CellComplex.delete_rename σ.injective C {u, v}).symm

private theorem canonical_start {n : Nat} (h3 : 3 ≤ n) (h9 : n ≤ 9) :
    localComplex (List.range n) 3 =
      CellComplex.ofTriangles (Finset.range n) (face (List.range n)) := by
  interval_cases n <;> decide +kernel

private theorem canonical_finish {n : Nat} (h3 : 3 ≤ n) (h9 : n ≤ 9) :
    localComplex (List.range n) n = wholeFace (List.range n) := by
  interval_cases n <;> decide +kernel

private theorem canonical_step {n k : Nat}
    (h3 : 3 ≤ n) (h9 : n ≤ 9) (hk3 : 3 ≤ k) (hkn : k < n) :
    FaceMergeStep (List.range n) (localComplex (List.range n) k)
      (localComplex (List.range n) (k + 1)) := by
  have hfinite : 0 ∈ List.range n ∧ k - 1 ∈ List.range n ∧ 0 ≠ k - 1 ∧
      orderedPair 0 (k - 1) ∉ boundaryEdges (List.range n) ∧
      ({0, k - 1} : CellComplex.Edge) ∈ (localComplex (List.range n) k).edges ∧
      localComplex (List.range n) (k + 1) =
        CellComplex.delete (localComplex (List.range n) k) {0, k - 1} := by
    interval_cases n <;> interval_cases k <;> decide +kernel
  exact ⟨0, hfinite.1, k - 1, hfinite.2.1, hfinite.2.2⟩

theorem local_start {cycle : List Nat}
    (hn : cycle.Nodup) (h3 : 3 ≤ cycle.length) (h9 : cycle.length ≤ 9) :
    localComplex cycle 3 = CellComplex.ofTriangles cycle.toFinset (face cycle) := by
  obtain ⟨σ, hσ⟩ := exists_cycle_permutation cycle hn
  have h := congrArg (CellComplex.rename σ) (canonical_start h3 h9)
  rw [← localComplex_map, hσ, CellComplex.ofTriangles_rename, ← face_map, hσ] at h
  have hv : (Finset.range cycle.length).image σ = cycle.toFinset := by
    have hrange : (List.range cycle.length).toFinset = Finset.range cycle.length := by
      ext v
      simp
    simpa only [list_toFinset_map, hrange] using congrArg List.toFinset hσ
  simpa only [hv] using h

theorem local_finish {cycle : List Nat}
    (hn : cycle.Nodup) (h3 : 3 ≤ cycle.length) (h9 : cycle.length ≤ 9) :
    localComplex cycle cycle.length = wholeFace cycle := by
  obtain ⟨σ, hσ⟩ := exists_cycle_permutation cycle hn
  have h := congrArg (CellComplex.rename σ) (canonical_finish h3 h9)
  simpa only [← localComplex_map, ← wholeFace_map, hσ] using h

theorem local_step {cycle : List Nat}
    (hn : cycle.Nodup) (h3 : 3 ≤ cycle.length) (h9 : cycle.length ≤ 9)
    {k : Nat} (hk3 : 3 ≤ k) (hkn : k < cycle.length) :
    FaceMergeStep cycle (localComplex cycle k) (localComplex cycle (k + 1)) := by
  obtain ⟨σ, hσ⟩ := exists_cycle_permutation cycle hn
  have h := (canonical_step h3 h9 hk3 hkn).rename σ
  simpa only [← localComplex_map, hσ] using h

theorem local_merge_path {cycle : List Nat}
    (hn : cycle.Nodup) (h3 : 3 ≤ cycle.length) (h9 : cycle.length ≤ 9) :
    Relation.ReflTransGen (FaceMergeStep cycle) (localComplex cycle 3) (wholeFace cycle) := by
  have hpath : ∀ r k : Nat, 3 ≤ k → k + r = cycle.length →
      Relation.ReflTransGen (FaceMergeStep cycle)
        (localComplex cycle k) (localComplex cycle cycle.length) := by
    intro r
    induction r with
    | zero =>
      intro k hk hkr
      have heq : k = cycle.length := by omega
      subst k
      exact .refl
    | succ r ih =>
      intro k hk hkr
      exact (Relation.ReflTransGen.single (local_step hn h3 h9 hk (by omega))).trans
        (ih (k + 1) (by omega) (by omega))
  rw [← local_finish hn h3 h9]
  exact hpath (cycle.length - 3) 3 (by omega) (by omega)

/-- A local merge path lifts into a fixed surrounding cell structure.
All intermediate global graphs retain their original edges, which supplies
the required ordinary three-connectivity at each deletion. -/
theorem merge_path_overlay {cycle : List Nat} {C D : CellComplex.Complex}
    (hpath : Relation.ReflTransGen (FaceMergeStep cycle) C D)
    (R : CellComplex.Complex) (hcovered : CellComplex.FaceEdgesCovered R)
    (houtside : ∀ u ∈ cycle, ∀ v ∈ cycle, u ≠ v →
      orderedPair u v ∉ boundaryEdges cycle → ({u, v} : CellComplex.Edge) ∉ R.edges)
    (hconnected : ∀ L, CellComplex.ThreeConnected (CellComplex.overlay R L)) :
    Relation.ReflTransGen CellComplex.DeletionStep
      (CellComplex.overlay R C) (CellComplex.overlay R D) := by
  induction hpath with
  | refl => exact .refl
  | @tail B D path step ih =>
    obtain ⟨u, hu, v, hv, huv, hboundary, hedge, rfl⟩ := step
    apply ih.tail
    refine ⟨{u, v}, Finset.mem_union.mpr (Or.inr hedge), ?_, hconnected _⟩
    exact (CellComplex.delete_overlay R B {u, v} hcovered
      (houtside u hu v hv huv hboundary)).symm

end FanTriangulation

end Ununfoldability.Vertex.Minima
