module

public import Ununfoldability.Vertex.Minima.CellCensusData.Triangulations
public import Ununfoldability.Vertex.Minima.TriangulationData

@[expose] public section

/-! The triangle search and the deletion census use different encodings.
This file proves their compatibility, including the literal leaf
permutation. All face boundaries, rather than just graph edges, are
transported. Uncompiled draft. -/

namespace Ununfoldability.Vertex.Minima

namespace CellComplex

def ofTriangles (vertices : Finset Nat) (T : TriangulationSearch.Complex) : Complex :=
  ⟨vertices, T.biUnion (fun t => t.powersetCard 2),
    T.image (fun t => t.powersetCard 2)⟩

theorem powersetCard_image_perm (p : Equiv.Perm Nat) (t : Finset Nat) (k : Nat) :
    (t.image p).powersetCard k = (t.powersetCard k).image (fun e => e.image p) := by
  classical
  ext e
  simp only [Finset.mem_powersetCard, Finset.mem_image]
  constructor
  · rintro ⟨hesub, hecard⟩
    refine ⟨e.image p.symm, ⟨?_, ?_⟩, ?_⟩
    · intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨x, hx, hpx⟩ := Finset.mem_image.mp (hesub hw)
      simpa only [← hpx, Equiv.symm_apply_apply] using hx
    · simpa only [Finset.card_image_of_injective _ p.symm.injective] using hecard
    · simp only [Finset.image_image, Function.comp_def, Equiv.apply_symm_apply,
        Finset.image_id]
  · rintro ⟨s, ⟨hst, hscard⟩, rfl⟩
    exact ⟨Finset.image_subset_image hst,
      (Finset.card_image_of_injective _ p.injective).trans hscard⟩

theorem ofTriangles_rename (p : Equiv.Perm Nat) (vertices : Finset Nat)
    (T : TriangulationSearch.Complex) :
    rename p (ofTriangles vertices T) =
      ofTriangles (vertices.image p) (T.image (fun t => t.image p)) := by
  ext
  · rfl
  · simp only [rename, ofTriangles, renameEdge, Finset.biUnion_image,
      Finset.image_biUnion, powersetCard_image_perm]
  · simp only [rename, ofTriangles, renameFace, renameEdge, Finset.image_image,
      Function.comp_def, powersetCard_image_perm]

theorem ofTriangles_bounded (vertices : Finset Nat)
    (T : TriangulationSearch.Complex) (hT : ∀ t ∈ T, t ⊆ vertices) :
    Bounded (ofTriangles vertices T) := by
  constructor
  · intro e he
    obtain ⟨t, ht, het⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_powersetCard.mp het).1.trans (hT t ht)
  · intro f hf e he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hf
    exact (Finset.mem_powersetCard.mp he).1.trans (hT t ht)

end CellComplex

namespace TriangulationSearch

/-- Extending a finite permutation to all natural-number labels introduces
no extra vertices and agrees with every label used by the triangle set. -/
theorem permutation_extension {n : Nat} {l : List Nat}
    (hl : l.Perm (List.range n)) :
    ∃ p : Equiv.Perm Nat,
      (∀ v < n, p v = l.getD v 0) ∧ (Finset.range n).image p = Finset.range n := by
  classical
  have hlength : l.length = n := by simpa using hl.length_eq
  have hnodup : l.Nodup := hl.nodup_iff.mpr (List.nodup_range (n := n))
  let f : Fin n → Nat := fun i => l.getD i.val 0
  have hf : Function.Injective f := by
    intro i j hij
    have hi : i.val < l.length := by omega
    have hj : j.val < l.length := by omega
    have hget : l.get ⟨i.val, hi⟩ = l.get ⟨j.val, hj⟩ := by
      simpa only [f, List.getD_eq_get] using hij
    exact Fin.ext (congrArg Fin.val (hnodup.injective_get hget))
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair
    (fun i : Fin n => i.val) f Fin.val_injective hf
  have hagree : ∀ v < n, p v = l.getD v 0 := fun v hv => hp ⟨v, hv⟩
  refine ⟨p, hagree, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    have hwn := Finset.mem_range.mp hw
    rw [hagree w hwn]
    have hwl : w < l.length := by omega
    have hm : l.getD w 0 ∈ l := by
      simpa only [List.getD_eq_getElem l 0 hwl] using (List.getElem_mem hwl)
    exact Finset.mem_range.mpr (List.mem_range.mp (hl.mem_iff.mp hm))
  · simp only [Finset.card_image_of_injective _ p.injective, le_refl]

/-- Exact triangle-boundary equality for the 73 literal census targets. -/
theorem target_cell_codes : ∀ t ∈ TriangulationData.targets,
    CellComplex.ofTriangles (Finset.range t.incidence.vertices)
      (incidenceTriangles t.incidence) = CellComplex.ofIncidence t.incidence := by
  decide +kernel

theorem ValidWitness.cell_isomorphic {n : Nat} {T : Complex} {w : LeafWitness}
    (hn : w.vertices = n) (hsource : w.source = T)
    (hT : T ⊆ triangles n) (hw : ValidWitness TriangulationData.targets w) :
    CellComplex.Isomorphic (CellComplex.ofTriangles (Finset.range n) T)
      (CellComplex.ofIncidence
        (TriangulationData.targets.getD w.target ⟨"", ⟨0, [], []⟩⟩).incidence) := by
  classical
  obtain ⟨hi, hperm, hvertices, htriangles⟩ := hw
  rw [hn] at hperm hvertices
  rw [hsource] at htriangles
  obtain ⟨p, hagree, hrange⟩ := permutation_extension hperm
  have hrename : T.image (fun t => t.image p) = renameComplex w.permutation T := by
    apply Finset.image_congr
    intro t ht
    apply Finset.image_congr
    intro v hv
    exact hagree v (Finset.mem_range.mp ((Finset.mem_powersetCard.mp (hT ht)).1 hv))
  refine ⟨p, ?_⟩
  rw [CellComplex.ofTriangles_rename, hrange, hrename, htriangles, ← hvertices]
  apply target_cell_codes
  simpa only [List.getD_eq_getElem _ _ hi] using
    (List.getElem_mem hi : TriangulationData.targets[w.target] ∈ TriangulationData.targets)

theorem ValidWitness.cell_represented {n : Nat} {T : Complex} {w : LeafWitness}
    (hn : w.vertices = n) (hsource : w.source = T)
    (hT : T ⊆ triangles n) (hw : ValidWitness TriangulationData.targets w) :
    CellComplex.Represented CellCensusData.Maps.maps
      (CellComplex.ofTriangles (Finset.range n) T) := by
  have hiso := hw.cell_isomorphic hn hsource hT
  let target := (TriangulationData.targets.getD w.target ⟨"", ⟨0, [], []⟩⟩).incidence
  have hmem : CellComplex.ofIncidence target ∈ CellCensusData.Triangulations.maps := by
    apply List.mem_map.mpr
    refine ⟨TriangulationData.targets.getD w.target ⟨"", ⟨0, [], []⟩⟩, ?_, rfl⟩
    simpa only [List.getD_eq_getElem _ _ hw.1] using (List.getElem_mem hw.1)
  obtain ⟨C, hC, htarget⟩ := CellCensusData.Triangulations.represented _ hmem
  exact ⟨C, hC, hiso.trans htarget⟩

end TriangulationSearch

end Ununfoldability.Vertex.Minima
