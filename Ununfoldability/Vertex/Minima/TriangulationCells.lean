module

public import Ununfoldability.Vertex.Minima.CellCensusData.Triangulations
public import Ununfoldability.Vertex.Minima.TriangulationRename

@[expose] public section

/-! The triangle search and the deletion census use different encodings.
This file proves their compatibility, including the literal leaf
permutation. All face boundaries, rather than just graph edges, are
transported. -/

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
    · rw [Finset.image_image]
      have h : (p : Nat → Nat) ∘ p.symm = id := funext p.apply_symm_apply
      rw [h, Finset.image_id]
  · rintro ⟨s, ⟨hst, hscard⟩, rfl⟩
    exact ⟨Finset.image_subset_image hst,
      (Finset.card_image_of_injective _ p.injective).trans hscard⟩

theorem ofTriangles_rename (p : Equiv.Perm Nat) (vertices : Finset Nat)
    (T : TriangulationSearch.Complex) :
    rename p (ofTriangles vertices T) =
      ofTriangles (vertices.image p) (T.image (fun t => t.image p)) := by
  ext
  · rfl
  · simp only [rename, ofTriangles, Finset.biUnion_image,
      Finset.image_biUnion, powersetCard_image_perm]
    rfl
  · simp only [rename, ofTriangles, renameFace, Finset.image_image,
      Function.comp_def, powersetCard_image_perm]
    rfl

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

/-- Exact triangle-boundary equality for the literal census targets. -/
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
