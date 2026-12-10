module

public import Ununfoldability.Vertex.SurfaceReindexing
public import Ununfoldability.Vertex.Minima.FanEdgeIncidence

@[expose] public section

noncomputable section

/-! Relabeling the full original cyclic vertex links and their chord
alternation predicates. The face permutation is extended to natural-number
labels only to use the existing finite rotation representation. Every
actual face label agrees with the supplied face equivalence. Uncompiled draft. -/

namespace Ununfoldability.Vertex

open Minima

namespace Minima

theorem boundary_pair_iff_boundaryEdge (cycle : List Nat) (u v : Nat) :
    orderedPair u v ∈ Incidence.boundaryEdges cycle ↔ boundaryEdge cycle u v = true := by
  constructor
  · intro he
    obtain ⟨i, hi, hends⟩ := List.mem_map.mp he
    exact (boundaryEdge_true_iff cycle u v).mpr
      ⟨i, List.mem_range.mp hi, (Incidence.orderedPair_eq_iff _ _ _ _).mp hends⟩
  · intro he
    obtain ⟨i, hi, hends⟩ := (boundaryEdge_true_iff cycle u v).mp he
    exact List.mem_map.mpr
      ⟨i, List.mem_range.mpr hi, (Incidence.orderedPair_eq_iff _ _ _ _).mpr hends⟩

theorem boundary_pair_map_perm (cycle : List Nat) (σ : Equiv.Perm Nat) (u v : Nat) :
    orderedPair (σ u) (σ v) ∈ Incidence.boundaryEdges (cycle.map σ) ↔
      orderedPair u v ∈ Incidence.boundaryEdges cycle := by
  calc
    _ ↔ 0 < (Incidence.boundaryEdges (cycle.map σ)).count (orderedPair (σ u) (σ v)) :=
      List.count_pos_iff.symm
    _ ↔ 0 < (Incidence.boundaryEdges cycle).count (orderedPair u v) := by
      rw [Incidence.boundary_count_map]
    _ ↔ _ := List.count_pos_iff

theorem idxOf_map_perm (cycle : List Nat) (σ : Equiv.Perm Nat) (u : Nat) :
    (cycle.map σ).idxOf (σ u) = cycle.idxOf u := by
  induction cycle with
  | nil => simp
  | cons v cycle ih =>
    by_cases hv : v = u
    · subst v
      simp
    · have hv' : σ v ≠ σ u := fun heq => hv (σ.injective heq)
      rw [List.map_cons, List.idxOf_cons_ne _ hv', List.idxOf_cons_ne _ hv, ih]

theorem chordsInterlace_ordered_iff (cycle : List Nat) (a b c d : Nat) :
    ChordsInterlace cycle (orderedPair a b) (orderedPair c d) ↔
      PositionsAlternate (cycle.idxOf a) (cycle.idxOf b) (cycle.idxOf c) (cycle.idxOf d) := by
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · simp only [ChordsInterlace, orderedPair, min_eq_left hab, max_eq_right hab,
      min_eq_left hcd, max_eq_right hcd]
  · simpa only [ChordsInterlace, orderedPair, min_eq_left hab, max_eq_right hab,
      min_eq_right hdc, max_eq_left hdc] using
      (PositionsAlternate.swap_right (a := cycle.idxOf a) (b := cycle.idxOf b)
        (c := cycle.idxOf d) (d := cycle.idxOf c))
  · simpa only [ChordsInterlace, orderedPair, min_eq_right hba, max_eq_left hba,
      min_eq_left hcd, max_eq_right hcd] using
      (PositionsAlternate.swap_left (a := cycle.idxOf b) (b := cycle.idxOf a)
        (c := cycle.idxOf c) (d := cycle.idxOf d))
  · simpa only [ChordsInterlace, orderedPair, min_eq_right hba, max_eq_left hba,
      min_eq_right hdc, max_eq_left hdc] using
      ((PositionsAlternate.swap_left (a := cycle.idxOf b) (b := cycle.idxOf a)
        (c := cycle.idxOf d) (d := cycle.idxOf c)).trans
        (PositionsAlternate.swap_right (a := cycle.idxOf a) (b := cycle.idxOf b)
          (c := cycle.idxOf d) (d := cycle.idxOf c)))

theorem chordsInterlace_map_perm (cycle : List Nat) (σ : Equiv.Perm Nat) (a b c d : Nat) :
    ChordsInterlace (cycle.map σ) (orderedPair (σ a) (σ b)) (orderedPair (σ c) (σ d)) ↔
      ChordsInterlace cycle (orderedPair a b) (orderedPair c d) := by
  rw [chordsInterlace_ordered_iff, chordsInterlace_ordered_iff]
  simp only [idxOf_map_perm]

theorem mem_map_inverse_perm (cycle : List Nat) (σ : Equiv.Perm Nat) (u : Nat) :
    u ∈ cycle.map σ.symm ↔ σ u ∈ cycle := by
  constructor
  · intro hu
    obtain ⟨v, hv, heq⟩ := List.mem_map.mp hu
    have hveq : v = σ u := by
      simpa only [Equiv.apply_symm_apply] using congrArg σ heq
    simpa only [hveq] using hv
  · intro hu
    exact List.mem_map.mpr ⟨σ u, hu, σ.symm_apply_apply u⟩

end Minima

namespace SurfaceReindexing

variable {S T : PolyhedralSurface} (R : SurfaceReindexing S T)

theorem exists_facePermutation : ∃ σ : Equiv.Perm Nat,
    ∀ f : Fin S.incidence.faces.length, σ f.val = (R.face f).val := by
  apply Equiv.Perm.exists_extending_pair
    (fun f : Fin S.incidence.faces.length => f.val) (fun f => (R.face f).val)
    Fin.val_injective
  intro f g heq
  exact R.face.injective (Fin.ext heq)

def facePermutation : Equiv.Perm Nat := Classical.choose R.exists_facePermutation

@[simp] theorem facePermutation_apply (f : Fin S.incidence.faces.length) :
    R.facePermutation f.val = (R.face f).val :=
  Classical.choose_spec R.exists_facePermutation f

@[simp] theorem facePermutation_symm_apply (f : Fin T.incidence.faces.length) :
    R.facePermutation.symm f.val = (R.face.symm f).val := by
  apply R.facePermutation.injective
  simp only [Equiv.apply_symm_apply, facePermutation_apply]

theorem facePermutation_bounded (v : Nat) :
    v < S.incidence.faces.length ↔ R.facePermutation v < T.incidence.faces.length := by
  constructor
  · intro hv
    simpa only [← R.facePermutation_apply ⟨v, hv⟩] using (R.face ⟨v, hv⟩).isLt
  · intro hv
    have hb := (R.face.symm ⟨R.facePermutation v, hv⟩).isLt
    simpa only [← R.facePermutation_symm_apply ⟨R.facePermutation v, hv⟩,
      Equiv.symm_apply_apply] using hb

theorem incidentFaces_mem (v f : Nat) :
    f ∈ incidentFaces S.incidence v ↔
      R.facePermutation f ∈ incidentFaces T.incidence (R.vertex v) := by
  have hs : f ∈ incidentFaces S.incidence v ↔
      f < S.incidence.faces.length ∧ v ∈ S.incidence.faces.getD f [] := by
    simp [incidentFaces]
  have ht : R.facePermutation f ∈ incidentFaces T.incidence (R.vertex v) ↔
      R.facePermutation f < T.incidence.faces.length ∧
        R.vertex v ∈ T.incidence.faces.getD (R.facePermutation f) [] := by
    simp [incidentFaces]
  rw [hs, ht]
  constructor
  · rintro ⟨hf, hv⟩
    refine ⟨(R.facePermutation_bounded f).mp hf, ?_⟩
    simpa only [R.facePermutation_apply ⟨f, hf⟩] using (R.cycle_mem ⟨f, hf⟩ v).mp hv
  · rintro ⟨hf, hv⟩
    have hf' := (R.facePermutation_bounded f).mpr hf
    refine ⟨hf', (R.cycle_mem ⟨f, hf'⟩ v).mpr ?_⟩
    simpa only [R.facePermutation_apply ⟨f, hf'⟩] using hv

theorem boundary_pair (f : Fin S.incidence.faces.length) (u v : Nat) :
    orderedPair u v ∈ Incidence.boundaryEdges (S.incidence.faces.getD f.val []) ↔
      orderedPair (R.vertex u) (R.vertex v) ∈
        Incidence.boundaryEdges (T.incidence.faces.getD (R.face f).val []) := by
  rw [boundary_pair_iff_boundaryEdge, boundary_pair_iff_boundaryEdge]
  exact R.boundary_edge f u v

theorem sharesBoundaryEdgeAt (v : Nat) (f g : Fin S.incidence.faces.length) :
    SharesBoundaryEdgeAt S.incidence v f.val g.val ↔
      SharesBoundaryEdgeAt T.incidence (R.vertex v) (R.face f).val (R.face g).val := by
  constructor
  · rintro ⟨w, hw, hwv, hf, hg⟩
    refine ⟨R.vertex w, List.mem_range.mpr ((R.vertex_mem w).mp (List.mem_range.mp hw)),
      (fun heq => hwv (R.vertex.injective heq)),
      (R.boundary_pair f v w).mp hf, (R.boundary_pair g v w).mp hg⟩
  · rintro ⟨w, hw, hwv, hf, hg⟩
    have hb : R.vertex.symm w < S.incidence.vertices :=
      (R.vertex_mem _).mpr (by simpa only [Equiv.apply_symm_apply] using List.mem_range.mp hw)
    refine ⟨R.vertex.symm w, List.mem_range.mpr hb, ?_,
      (R.boundary_pair f v _).mpr ?_, (R.boundary_pair g v _).mpr ?_⟩
    · intro heq
      apply hwv
      simpa only [Equiv.apply_symm_apply] using congrArg R.vertex heq
    · simpa only [Equiv.apply_symm_apply] using hf
    · simpa only [Equiv.apply_symm_apply] using hg

theorem vertexRotation_pullback {v : Nat} (hv : v < S.incidence.vertices)
    {rotation : List Nat} (hr : IsVertexRotation T.incidence (R.vertex v) rotation) :
    IsVertexRotation S.incidence v (rotation.map R.facePermutation.symm) := by
  have hnodup : (rotation.map R.facePermutation.symm).Nodup :=
    hr.2.2.1.map R.facePermutation.symm.injective
  have hincnodup : (incidentFaces S.incidence v).Nodup :=
    (List.nodup_range).filter _
  have hperm : (rotation.map R.facePermutation.symm).Perm (incidentFaces S.incidence v) := by
    apply (List.perm_ext_iff_of_nodup hnodup hincnodup).mpr
    intro f
    rw [mem_map_inverse_perm, hr.2.2.2.1.mem_iff, ← R.incidentFaces_mem]
  refine ⟨hv, by simpa only [List.length_map] using hr.2.1, hnodup, hperm, ?_⟩
  intro f hf g hg hfg
  have hfbound : f < S.incidence.faces.length :=
    List.mem_range.mp (List.mem_filter.mp hf).1
  have hgbound : g < S.incidence.faces.length :=
    List.mem_range.mp (List.mem_filter.mp hg).1
  calc
    _ ↔ orderedPair (R.facePermutation f) (R.facePermutation g) ∈
        Incidence.boundaryEdges rotation := by
      simpa only [Equiv.symm_apply_apply] using
        boundary_pair_map_perm rotation R.facePermutation.symm
          (R.facePermutation f) (R.facePermutation g)
    _ ↔ SharesBoundaryEdgeAt T.incidence (R.vertex v)
        (R.facePermutation f) (R.facePermutation g) :=
      hr.2.2.2.2 _ ((R.incidentFaces_mem v f).mp hf)
        _ ((R.incidentFaces_mem v g).mp hg)
        (fun heq => hfg (R.facePermutation.injective heq))
    _ ↔ _ := by
      simpa only [R.facePermutation_apply ⟨f, hfbound⟩,
        R.facePermutation_apply ⟨g, hgbound⟩] using
        (R.sharesBoundaryEdgeAt v ⟨f, hfbound⟩ ⟨g, hgbound⟩).symm

def pullbackRotations (rotations : VertexRotations) : VertexRotations :=
  (List.range S.incidence.vertices).map fun v =>
    (rotations.getD (R.vertex v) []).map R.facePermutation.symm

theorem pullbackRotations_getD (rotations : VertexRotations) {v : Nat}
    (hv : v < S.incidence.vertices) :
    (R.pullbackRotations rotations).getD v [] =
      (rotations.getD (R.vertex v) []).map R.facePermutation.symm := by
  unfold pullbackRotations
  rw [List.getD_eq_getElem _ [] (by simpa only [List.length_map, List.length_range] using hv)]
  simp only [List.getElem_map, List.getElem_range]

theorem pullbackRotations_valid {rotations : VertexRotations}
    (hr : IsRotationSystem T.incidence rotations) :
    IsRotationSystem S.incidence (R.pullbackRotations rotations) := by
  refine ⟨by simp only [pullbackRotations, List.length_map, List.length_range], ?_⟩
  intro v hv
  have hv' := List.mem_range.mp hv
  rw [R.pullbackRotations_getD rotations hv']
  exact R.vertexRotation_pullback hv'
    (hr.2 _ (List.mem_range.mpr ((R.vertex_mem v).mp hv')))

theorem chordsInterlace_pullback (rotations : VertexRotations) {v : Nat}
    (hv : v < S.incidence.vertices) (a b c d : Fin S.incidence.faces.length) :
    ChordsInterlace ((R.pullbackRotations rotations).getD v [])
        (orderedPair a.val b.val) (orderedPair c.val d.val) ↔
      ChordsInterlace (rotations.getD (R.vertex v) [])
        (orderedPair (R.face a).val (R.face b).val)
        (orderedPair (R.face c).val (R.face d).val) := by
  rw [R.pullbackRotations_getD rotations hv]
  have h := chordsInterlace_map_perm (rotations.getD (R.vertex v) [])
    R.facePermutation.symm (R.facePermutation a.val) (R.facePermutation b.val)
      (R.facePermutation c.val) (R.facePermutation d.val)
  simp only [Equiv.symm_apply_apply] at h
  simpa only [facePermutation_apply] using h

end SurfaceReindexing

end Ununfoldability.Vertex

end
