module

public import Ununfoldability.Vertex.Minima.CellComplex
public import Ununfoldability.Vertex.Minima.IncidenceFan

@[expose] public section

noncomputable section

/-!
# Reindexing an actual polygon by its complete boundary edge set

A cell-code isomorphism retains the full unordered edge set of every
original face. This is enough to transport a simple filled polygon to a
different traversal of the same labeled boundary; no uniqueness theorem
for planar graph embeddings is needed. Uncompiled draft.
-/

namespace Ununfoldability.Vertex

open Set
open Minima

namespace Minima.CellComplex

theorem pair_ordered_boundary (u v : Nat) : pair (orderedPair u v) = {u, v} := by
  rcases le_total u v with huv | hvu
  · simp [pair, orderedPair, min_eq_left huv, max_eq_right huv]
  · simp [pair, orderedPair, min_eq_right hvu, max_eq_left hvu, Finset.pair_comm]

theorem pair_mem_face_iff (cycle : List Nat) (u v : Nat) :
    ({u, v} : Finset Nat) ∈ face cycle ↔ boundaryEdge cycle u v = true := by
  constructor
  · intro he
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    rw [pair_ordered_boundary] at heq
    have hsets := congrArg (fun s : Finset Nat => (s : Set Nat)) heq
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.pair_eq_pair_iff] at hsets
    exact (boundaryEdge_true_iff cycle u v).mpr ⟨i, List.mem_range.mp hi, hsets⟩
  · intro hedge
    obtain ⟨i, hi, hends⟩ := (boundaryEdge_true_iff cycle u v).mp hedge
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    refine ⟨orderedPair (cycle.getD i 0) (cycle.getD ((i + 1) % cycle.length) 0),
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, ?_⟩
    rw [pair_ordered_boundary]
    rcases hends with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · rw [hu, hv]
    · rw [hu, hv, Finset.pair_comm]

theorem face_vertices (cycle : List Nat) : (face cycle).biUnion id = cycle.toFinset := by
  ext v
  constructor
  · intro hv
    obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    have hends := Incidence.boundaryEdges_endpoints hp
    change v ∈ ({p.1, p.2} : Finset Nat) at hve
    rcases Finset.mem_insert.mp hve with h | h
    · exact List.mem_toFinset.mpr (h.symm ▸ hends.1)
    · exact List.mem_toFinset.mpr ((Finset.mem_singleton.mp h).symm ▸ hends.2)
  · intro hv
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hv)
    have hget : cycle.getD i.val 0 = v := (List.getD_eq_get cycle 0 i).trans hi
    apply Finset.mem_biUnion.mpr
    refine ⟨{v, cycle.getD ((i.val + 1) % cycle.length) 0}, ?_, by simp⟩
    apply (pair_mem_face_iff cycle _ _).mpr
    exact (boundaryEdge_true_iff cycle _ _).mpr ⟨i.val, i.isLt, Or.inl ⟨hget, rfl⟩⟩

theorem renameFace_vertices (p : Nat → Nat) (f : Face) :
    (renameFace p f).biUnion id = (f.biUnion id).image p := by
  ext v
  constructor
  · intro hv
    obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hve
    exact Finset.mem_image.mpr ⟨u, Finset.mem_biUnion.mpr ⟨d, hd, hu⟩, rfl⟩
  · intro hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨d, hd, hud⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_biUnion.mpr ⟨renameEdge p d,
      Finset.mem_image.mpr ⟨d, hd, rfl⟩, Finset.mem_image.mpr ⟨u, hud, rfl⟩⟩

theorem cycle_vertices_of_face_relabel {first second : List Nat} (σ : Equiv.Perm Nat)
    (hcode : face second = renameFace σ (face first)) :
    second.toFinset = first.toFinset.image σ := by
  have h := congrArg (fun f : Face => f.biUnion id) hcode
  simpa only [face_vertices, renameFace_vertices] using h

theorem cycle_mem_of_face_relabel {first second : List Nat} (σ : Equiv.Perm Nat)
    (hcode : face second = renameFace σ (face first)) (v : Nat) :
    v ∈ second ↔ σ.symm v ∈ first := by
  have hsets := cycle_vertices_of_face_relabel σ hcode
  have hfin : v ∈ second.toFinset ↔ σ.symm v ∈ first.toFinset := by
    rw [hsets]
    constructor
    · rintro hv
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hv
      have huEq : u = σ.symm v := by rw [← heq, σ.symm_apply_apply]
      simpa only [huEq] using hu
    · intro hv
      exact Finset.mem_image.mpr ⟨σ.symm v, hv, σ.apply_symm_apply v⟩
  simpa only [List.mem_toFinset] using hfin

theorem boundaryEdge_of_face_relabel {first second : List Nat} (σ : Equiv.Perm Nat)
    (hcode : face second = renameFace σ (face first)) (u v : Nat) :
    boundaryEdge second u v = true ↔ boundaryEdge first (σ.symm u) (σ.symm v) = true := by
  rw [← pair_mem_face_iff, ← pair_mem_face_iff, hcode]
  have hpair : renameEdge σ ({σ.symm u, σ.symm v} : Finset Nat) = {u, v} := by
    simp [renameEdge]
  rw [← hpair, mem_renameFace σ.injective]

end Minima.CellComplex

private theorem segment_subset_polygonBoundary {cycle : List Nat} {point : Nat → Plane}
    (u v : Nat) (hedge : boundaryEdge cycle u v = true) :
    segment ℝ (point u) (point v) ⊆ polygonBoundary cycle point := by
  obtain ⟨i, hi, hends⟩ := (boundaryEdge_true_iff cycle u v).mp hedge
  intro p hp
  refine ⟨i, hi, ?_⟩
  rcases hends with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · simpa only [polygonEdge, hu, hv] using hp
  · simpa only [polygonEdge, hu, hv, segment_symm ℝ (point v) (point u)] using hp

theorem polygonBoundary_of_face_relabel {first second : List Nat}
    (point : Nat → Plane) (σ : Equiv.Perm Nat)
    (hcode : Minima.CellComplex.face second =
      Minima.CellComplex.renameFace σ (Minima.CellComplex.face first)) :
    polygonBoundary second (fun v => point (σ.symm v)) = polygonBoundary first point := by
  ext p
  constructor
  · rintro ⟨i, hi, hp⟩
    have hedge : boundaryEdge second (second.getD i 0)
        (second.getD ((i + 1) % second.length) 0) = true :=
      (boundaryEdge_true_iff second _ _).mpr ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩
    have hsource := (Minima.CellComplex.boundaryEdge_of_face_relabel σ hcode _ _).mp hedge
    exact segment_subset_polygonBoundary _ _ hsource hp
  · rintro ⟨i, hi, hp⟩
    have hedge : boundaryEdge first (first.getD i 0)
        (first.getD ((i + 1) % first.length) 0) = true :=
      (boundaryEdge_true_iff first _ _).mpr ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩
    have htarget : boundaryEdge second (σ (first.getD i 0))
        (σ (first.getD ((i + 1) % first.length) 0)) = true := by
      apply (Minima.CellComplex.boundaryEdge_of_face_relabel σ hcode _ _).mpr
      simpa only [σ.symm_apply_apply] using hedge
    apply segment_subset_polygonBoundary _ _ htarget
    simpa only [polygonEdge, σ.symm_apply_apply] using hp

/-- Transport an actual filled polygon to a relabeled traversal with the
same complete boundary edge code. Regions and planar coordinates are
preserved exactly, up to the original vertex permutation. -/
def PolygonRegion.reindexBoundary {first second : List Nat} (P : PolygonRegion first)
    (σ : Equiv.Perm Nat) (hnodup : second.Nodup) (hlen : 3 ≤ second.length)
    (hcode : Minima.CellComplex.face second =
      Minima.CellComplex.renameFace σ (Minima.CellComplex.face first)) : PolygonRegion second := by
  let point := fun v => P.vertex (σ.symm v)
  have hmem := Minima.CellComplex.cycle_mem_of_face_relabel σ hcode
  have hedge := Minima.CellComplex.boundaryEdge_of_face_relabel σ hcode
  refine {
    region := P.region
    vertex := point
    simple_boundary := ?_
    interior_connected := P.interior_connected
    closure_interior := P.closure_interior
    frontier_eq := P.frontier_eq.trans (polygonBoundary_of_face_relabel P.vertex σ hcode).symm
    hull_containment := ?_ }
  · refine ⟨hlen, hnodup, ?_, ?_⟩
    · intro u hu v hv heq
      apply σ.symm.injective
      exact P.vertex_inj
        (List.mem_toFinset.mpr ((hmem u).mp (List.mem_toFinset.mp hu)))
        (List.mem_toFinset.mpr ((hmem v).mp (List.mem_toFinset.mp hv))) heq
    · intro i hi j hj hij p hpi hpj
      have hei : boundaryEdge first (σ.symm (second.getD i 0))
          (σ.symm (second.getD ((i + 1) % second.length) 0)) = true :=
        (hedge _ _).mp ((boundaryEdge_true_iff second _ _).mpr
          ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩)
      have hej : boundaryEdge first (σ.symm (second.getD j 0))
          (σ.symm (second.getD ((j + 1) % second.length) 0)) = true :=
        (hedge _ _).mp ((boundaryEdge_true_iff second _ _).mpr
          ⟨j, hj, Or.inl ⟨rfl, rfl⟩⟩)
      have hne : ({σ.symm (second.getD i 0),
          σ.symm (second.getD ((i + 1) % second.length) 0)} : Finset Nat) ≠
          {σ.symm (second.getD j 0), σ.symm (second.getD ((j + 1) % second.length) 0)} := by
        intro heq
        have himage := congrArg (fun s : Finset Nat => s.image σ) heq
        simp only [Finset.image_insert, Finset.image_singleton, σ.apply_symm_apply] at himage
        exact hij (boundary_index_pair_injective hnodup hlen hi hj himage)
      exact P.simple_boundary.boundary_segments_meet _ _ _ _ hei hej hne p hpi hpj
  · have himage : point '' (second.toFinset : Set Nat) =
        P.vertex '' (first.toFinset : Set Nat) := by
      ext p
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨σ.symm v, List.mem_toFinset.mpr ((hmem v).mp (List.mem_toFinset.mp hv)), rfl⟩
      · rintro ⟨v, hv, rfl⟩
        refine ⟨σ v, List.mem_toFinset.mpr ((hmem (σ v)).mpr ?_), ?_⟩
        · simpa only [σ.symm_apply_apply] using List.mem_toFinset.mp hv
        · exact congrArg P.vertex (σ.symm_apply_apply v)
    rw [himage]
    exact P.hull_containment

end Ununfoldability.Vertex

end
