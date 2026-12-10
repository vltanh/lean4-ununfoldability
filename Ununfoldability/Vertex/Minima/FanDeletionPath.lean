module

public import Ununfoldability.Vertex.Minima.FanCellMerge

@[expose] public section

/-!
# Recovering the original cells from the fan triangulation

Merge one original face at a time. A fresh fan diagonal has both endpoints
on its parent face and is not a boundary edge, so the original common-cell
rule excludes it from every other face. The surrounding cell codes are
therefore unchanged by its deletion. Every intermediate graph contains
all original graph edges and remains three-connected. Uncompiled draft.
-/

namespace Ununfoldability.Vertex.Minima.FanTriangulation

open Incidence

abbrev FaceIndex (g : Incidence) := Fin g.faces.length

/-- The original edges are retained explicitly throughout the merge. -/
def assembly (g : Incidence) (pieces : FaceIndex g → CellComplex.Complex) :
    CellComplex.Complex :=
  ⟨Finset.range g.vertices,
    (CellComplex.ofIncidence g).edges ∪ Finset.univ.biUnion (fun f => (pieces f).edges),
    Finset.univ.biUnion (fun f => (pieces f).faces)⟩

def surrounding (g : Incidence) (pieces : FaceIndex g → CellComplex.Complex)
    (f : FaceIndex g) : CellComplex.Complex :=
  ⟨Finset.range g.vertices,
    (CellComplex.ofIncidence g).edges ∪
      (Finset.univ.erase f).biUnion (fun k => (pieces k).edges),
    (Finset.univ.erase f).biUnion (fun k => (pieces k).faces)⟩

theorem assembly_overlay (g : Incidence) (pieces : FaceIndex g → CellComplex.Complex)
    (f : FaceIndex g) :
    assembly g pieces = CellComplex.overlay (surrounding g pieces f) (pieces f) := by
  have hins : insert f (Finset.univ.erase f) = (Finset.univ : Finset (FaceIndex g)) :=
    Finset.insert_erase (Finset.mem_univ f)
  have he : Finset.univ.biUnion (fun k => (pieces k).edges) =
      (pieces f).edges ∪ (Finset.univ.erase f).biUnion (fun k => (pieces k).edges) := by
    simpa only [Finset.biUnion_insert] using
      (congrArg (fun s : Finset (FaceIndex g) => s.biUnion (fun k => (pieces k).edges)) hins).symm
  have hf : Finset.univ.biUnion (fun k => (pieces k).faces) =
      (pieces f).faces ∪ (Finset.univ.erase f).biUnion (fun k => (pieces k).faces) := by
    simpa only [Finset.biUnion_insert] using
      (congrArg (fun s : Finset (FaceIndex g) => s.biUnion (fun k => (pieces k).faces)) hins).symm
  apply CellComplex.Complex.ext
  · rfl
  · change (CellComplex.ofIncidence g).edges ∪ _ =
      ((CellComplex.ofIncidence g).edges ∪ _) ∪ (pieces f).edges
    rw [he]
    ac_rfl
  · change Finset.univ.biUnion (fun k => (pieces k).faces) =
      (Finset.univ.erase f).biUnion (fun k => (pieces k).faces) ∪ (pieces f).faces
    rw [hf, Finset.union_comm]

theorem surrounding_update (g : Incidence) (pieces : FaceIndex g → CellComplex.Complex)
    (f : FaceIndex g) (D : CellComplex.Complex) :
    surrounding g (Function.update pieces f D) f = surrounding g pieces f := by
  apply CellComplex.Complex.ext
  · rfl
  · change (CellComplex.ofIncidence g).edges ∪ _ =
      (CellComplex.ofIncidence g).edges ∪ _
    congr 1
    apply Finset.biUnion_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  · apply Finset.biUnion_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]

theorem assembly_update (g : Incidence) (pieces : FaceIndex g → CellComplex.Complex)
    (f : FaceIndex g) (D : CellComplex.Complex) :
    assembly g (Function.update pieces f D) =
      CellComplex.overlay (surrounding g pieces f) D := by
  rw [assembly_overlay g (Function.update pieces f D) f, surrounding_update,
    Function.update_self]

theorem surrounding_faceEdgesCovered (g : Incidence)
    (pieces : FaceIndex g → CellComplex.Complex) (f : FaceIndex g)
    (hpieces : ∀ k, CellComplex.FaceEdgesCovered (pieces k)) :
    CellComplex.FaceEdgesCovered (surrounding g pieces f) := by
  intro cell hcell e he
  obtain ⟨k, hk, hck⟩ := Finset.mem_biUnion.mp hcell
  exact Finset.mem_union.mpr (Or.inr
    (Finset.mem_biUnion.mpr ⟨k, hk, hpieces k cell hck he⟩))

theorem surrounding_overlay_threeConnected {g : Incidence}
    (hg : Ununfoldability.Vertex.ThreeConnected g)
    (pieces : FaceIndex g → CellComplex.Complex) (f : FaceIndex g)
    (D : CellComplex.Complex) :
    CellComplex.ThreeConnected (CellComplex.overlay (surrounding g pieces f) D) := by
  apply (CellComplex.threeConnected_ofIncidence hg).mono
  · rfl
  · intro e he
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl he)))

theorem cell_face_edge_subset {cycle : List Nat} {e : CellComplex.Edge}
    (he : e ∈ CellComplex.face cycle) : e ⊆ cycle.toFinset := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  have hends := boundaryEdges_endpoints hq
  intro v hv
  simp only [CellComplex.pair, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact List.mem_toFinset.mpr hends.1
  · exact List.mem_toFinset.mpr hends.2

theorem wholeFace_faceEdgesCovered (cycle : List Nat) :
    CellComplex.FaceEdgesCovered (wholeFace cycle) := by
  intro cell hcell
  have heq : cell = CellComplex.face cycle := Finset.mem_singleton.mp hcell
  subst cell
  exact Finset.Subset.refl _

theorem localComplex_faceEdgesCovered (cycle : List Nat) (k : Nat) :
    CellComplex.FaceEdgesCovered (localComplex cycle k) := by
  intro cell hcell e he
  exact Finset.mem_biUnion.mpr ⟨cell, hcell, he⟩

/-- Processed faces retain their original cells; the others retain their
initial fan triangle codes. -/
def mixedPieces (g : Incidence) (processed : Finset (FaceIndex g))
    (f : FaceIndex g) : CellComplex.Complex :=
  if f ∈ processed then wholeFace (g.faces.getD f.val [])
  else localComplex (g.faces.getD f.val []) 3

theorem mixedPieces_faceEdgesCovered (g : Incidence) (processed : Finset (FaceIndex g))
    (f : FaceIndex g) : CellComplex.FaceEdgesCovered (mixedPieces g processed f) := by
  by_cases hf : f ∈ processed
  · simpa only [mixedPieces, if_pos hf] using
      wholeFace_faceEdgesCovered (g.faces.getD f.val [])
  · simpa only [mixedPieces, if_neg hf] using
      localComplex_faceEdgesCovered (g.faces.getD f.val []) 3

theorem mixedPieces_edge_subset {g : Incidence} (hw : g.WellFormed) (h9 : g.vertices ≤ 9)
    (processed : Finset (FaceIndex g)) (f : FaceIndex g) {e : CellComplex.Edge}
    (he : e ∈ (mixedPieces g processed f).edges) :
    e ⊆ (g.faces.getD f.val []).toFinset := by
  by_cases hf : f ∈ processed
  · simp only [mixedPieces, if_pos hf, wholeFace] at he
    exact cell_face_edge_subset he
  · have hlength := hw.cycle_at f
    have hlocal := local_start hlength.2.1 hlength.1
      ((hw.cycle_length_le_vertices f).trans h9)
    simp only [mixedPieces, if_neg hf, hlocal, CellComplex.ofTriangles] at he
    obtain ⟨t, ht, het⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_powersetCard.mp het).1.trans
      (face_triangle _ hlength.2.1 ht).2

theorem original_pair_mem_of_set {g : Incidence} (hw : g.WellFormed)
    {u v : Nat} (huv : u ≠ v)
    (he : ({u, v} : CellComplex.Edge) ∈ (CellComplex.ofIncidence g).edges) :
    orderedPair u v ∈ g.edges := by
  obtain ⟨e, hmem, hpair⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  have hu : u = e.1 ∨ u = e.2 := by
    have hm : u ∈ CellComplex.pair e := by rw [hpair]; simp
    simpa only [CellComplex.pair, Finset.mem_insert, Finset.mem_singleton] using hm
  have hv : v = e.1 ∨ v = e.2 := by
    have hm : v ∈ CellComplex.pair e := by rw [hpair]; simp
    simpa only [CellComplex.pair, Finset.mem_insert, Finset.mem_singleton] using hm
  have hle := (hw.edge_endpoints hmem).1.le
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact False.elim (huv rfl)
  · simpa only [orderedPair, min_eq_left hle, max_eq_right hle, Prod.eta] using hmem
  · simpa only [orderedPair, min_eq_right hle, max_eq_left hle, Prod.eta] using hmem
  · exact False.elim (huv rfl)

theorem diagonal_outside_surrounding {g : Incidence} (hw : g.WellFormed)
    (h9 : g.vertices ≤ 9) (processed : Finset (FaceIndex g)) (f : FaceIndex g)
    {u v : Nat} (hu : u ∈ g.faces.getD f.val []) (hv : v ∈ g.faces.getD f.val [])
    (huv : u ≠ v) (hboundary : orderedPair u v ∉ boundaryEdges (g.faces.getD f.val [])) :
    ({u, v} : CellComplex.Edge) ∉ (surrounding g (mixedPieces g processed) f).edges := by
  intro he
  rcases Finset.mem_union.mp he with horiginal | hother
  · exact hw.diagonal_not_original_edge f hu hv huv hboundary
      (original_pair_mem_of_set hw huv horiginal)
  · obtain ⟨k, hk, hek⟩ := Finset.mem_biUnion.mp hother
    have hfk : f ≠ k := Ne.symm (Finset.mem_erase.mp hk).1
    have hsub := mixedPieces_edge_subset hw h9 processed k hek
    exact hw.diagonal_unique_face f k hfk hu hv huv hboundary
      ⟨List.mem_toFinset.mp (hsub (by simp)), List.mem_toFinset.mp (hsub (by simp))⟩

theorem mixedPieces_insert (g : Incidence) (processed : Finset (FaceIndex g))
    (f : FaceIndex g) :
    Function.update (mixedPieces g processed) f (wholeFace (g.faces.getD f.val [])) =
      mixedPieces g (insert f processed) := by
  funext k
  by_cases hk : k = f
  · subst k
    simp only [Function.update_self, mixedPieces, Finset.mem_insert_self, if_true]
  · simp only [Function.update_of_ne hk, mixedPieces, Finset.mem_insert, hk, false_or]

theorem merge_original_face {g : Incidence} (hw : g.WellFormed) (h9 : g.vertices ≤ 9)
    (hg : Ununfoldability.Vertex.ThreeConnected g)
    (processed : Finset (FaceIndex g)) (f : FaceIndex g) (hf : f ∉ processed) :
    Relation.ReflTransGen CellComplex.DeletionStep
      (assembly g (mixedPieces g processed))
      (assembly g (mixedPieces g (insert f processed))) := by
  have hlength := hw.cycle_at f
  have hsource : assembly g (mixedPieces g processed) =
      CellComplex.overlay (surrounding g (mixedPieces g processed) f)
        (localComplex (g.faces.getD f.val []) 3) := by
    rw [assembly_overlay g (mixedPieces g processed) f]
    simp only [mixedPieces, if_neg hf]
  have htarget : assembly g (mixedPieces g (insert f processed)) =
      CellComplex.overlay (surrounding g (mixedPieces g processed) f)
        (wholeFace (g.faces.getD f.val [])) := by
    rw [← mixedPieces_insert g processed f, assembly_update]
  rw [hsource, htarget]
  exact merge_path_overlay
    (local_merge_path hlength.2.1 hlength.1 ((hw.cycle_length_le_vertices f).trans h9))
    (surrounding g (mixedPieces g processed) f)
    (surrounding_faceEdgesCovered g _ f (mixedPieces_faceEdgesCovered g processed))
    (fun _ hu _ hv huv hb => diagonal_outside_surrounding hw h9 processed f hu hv huv hb)
    (surrounding_overlay_threeConnected hg _ f)

theorem original_edges_subset_fan {g : Incidence} (hw : g.WellFormed) (h9 : g.vertices ≤ 9) :
    (CellComplex.ofIncidence g).edges ⊆
      (CellComplex.ofTriangles (Finset.range g.vertices) (complex g)).edges := by
  intro e he
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  have htwo := original_edge_count_two hw h9 hq
  have hpos : 0 < (TriangulationSearch.edgeFaces (complex g) q).card := by
    change 0 < TriangulationSearch.edgeCount (complex g) q
    rw [htwo]
    norm_num
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
  obtain ⟨ht, hqt⟩ := Finset.mem_filter.mp ht
  apply Finset.mem_biUnion.mpr
  refine ⟨t, ht, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
  · intro v hv
    simp only [CellComplex.pair, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hqt.1
    · exact hqt.2
  · exact Finset.card_pair (ne_of_lt (hw.edge_endpoints hq).1)

theorem assembly_empty {g : Incidence} (hw : g.WellFormed) (h9 : g.vertices ≤ 9) :
    assembly g (mixedPieces g ∅) =
      CellComplex.ofTriangles (Finset.range g.vertices) (complex g) := by
  have hpieces : ∀ f : FaceIndex g, mixedPieces g ∅ f =
      CellComplex.ofTriangles (g.faces.getD f.val []).toFinset
        (face (g.faces.getD f.val [])) := by
    intro f
    simp only [mixedPieces, Finset.notMem_empty, if_false]
    exact local_start (hw.cycle_at f).2.1 (hw.cycle_at f).1
      ((hw.cycle_length_le_vertices f).trans h9)
  have he : Finset.univ.biUnion (fun f => (mixedPieces g ∅ f).edges) =
      (complex g).biUnion (fun t => t.powersetCard 2) := by
    simp only [hpieces, CellComplex.ofTriangles, complex, Finset.biUnion_biUnion]
  have hf : Finset.univ.biUnion (fun f => (mixedPieces g ∅ f).faces) =
      (complex g).image (fun t => t.powersetCard 2) := by
    simp only [hpieces, CellComplex.ofTriangles, complex, Finset.biUnion_image]
  apply CellComplex.Complex.ext
  · rfl
  · change (CellComplex.ofIncidence g).edges ∪ _ = _
    rw [he]
    exact Finset.union_eq_right.mpr (original_edges_subset_fan hw h9)
  · exact hf

theorem assembly_univ {g : Incidence} (hw : g.WellFormed) :
    assembly g (mixedPieces g Finset.univ) = CellComplex.ofIncidence g := by
  have hpieces : ∀ f : FaceIndex g, mixedPieces g Finset.univ f =
      wholeFace (g.faces.getD f.val []) := by
    intro f
    simp only [mixedPieces, Finset.mem_univ, if_true]
  have he : Finset.univ.biUnion (fun f => (mixedPieces g Finset.univ f).edges) ⊆
      (CellComplex.ofIncidence g).edges := by
    intro e he
    obtain ⟨f, _, hef⟩ := Finset.mem_biUnion.mp he
    rw [hpieces] at hef
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hef)
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨q, hw.boundary_edge_mem f hq, rfl⟩)
  have hf : Finset.univ.biUnion (fun f => (mixedPieces g Finset.univ f).faces) =
      (CellComplex.ofIncidence g).faces := by
    ext cell
    constructor
    · intro hcell
      obtain ⟨f, _, hcf⟩ := Finset.mem_biUnion.mp hcell
      rw [hpieces] at hcf
      have hcf' : CellComplex.face (g.faces.getD f.val []) = cell :=
        (Finset.mem_singleton.mp hcf).symm
      apply List.mem_toFinset.mpr
      apply List.mem_map.mpr
      refine ⟨g.faces.getD f.val [], ?_, hcf'⟩
      simpa only [List.getD_eq_getElem _ _ f.isLt] using (List.getElem_mem f.isLt)
    · intro hcell
      obtain ⟨cycle, hcycle, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hcell)
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hcycle
      refine Finset.mem_biUnion.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, ?_⟩
      rw [hpieces]
      simp only [wholeFace, Finset.mem_singleton, List.getD_eq_getElem _ _ hi, hget]
  apply CellComplex.Complex.ext
  · rfl
  · exact Finset.union_eq_left.mpr he
  · exact hf

/-- The exact deletion path consumed by the checked cell census. It starts
with all fan triangle boundaries and ends with all original face boundaries. -/
theorem deletion_path {g : Incidence} (hw : g.WellFormed) (h9 : g.vertices ≤ 9)
    (hg : Ununfoldability.Vertex.ThreeConnected g) :
    Relation.ReflTransGen CellComplex.DeletionStep
      (CellComplex.ofTriangles (Finset.range g.vertices) (complex g))
      (CellComplex.ofIncidence g) := by
  have hall : ∀ processed : Finset (FaceIndex g),
      Relation.ReflTransGen CellComplex.DeletionStep
        (assembly g (mixedPieces g ∅)) (assembly g (mixedPieces g processed)) := by
    intro processed
    induction processed using Finset.induction_on with
    | empty => exact .refl
    | @insert f processed hf ih =>
      exact ih.trans (merge_original_face hw h9 hg processed f hf)
  simpa only [assembly_empty hw h9, assembly_univ hw] using hall Finset.univ

end Ununfoldability.Vertex.Minima.FanTriangulation
