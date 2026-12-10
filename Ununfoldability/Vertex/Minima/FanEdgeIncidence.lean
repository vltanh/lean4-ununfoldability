module

public import Ununfoldability.Vertex.Minima.IncidenceFan
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.List.Count

@[expose] public section

noncomputable section

/-!
# Exact edge incidences of the fan subdivision

The lower-bound census only needs at most nine original vertices. Local
fan identities are proved on the seven canonical face cycles of lengths
three through nine, then transported by an actual permutation of labels.
This avoids enumerating arbitrary face cycles or assuming subdivision
properties in a model field. Uncompiled source draft.
-/

namespace Ununfoldability.Vertex.Minima

open scoped BigOperators

namespace Incidence

theorem orderedPair_eq_iff (a b c d : Nat) :
    orderedPair a b = orderedPair c d ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  all_goals
    simp only [orderedPair, Prod.mk.injEq, min_eq_left, min_eq_right,
      max_eq_left, max_eq_right, *]
    omega

def renameEdge (σ : Equiv.Perm Nat) (e : Pair) : Pair := orderedPair (σ e.1) (σ e.2)

theorem renameEdge_ordered (σ : Equiv.Perm Nat) (u v : Nat) :
    renameEdge σ (orderedPair u v) = orderedPair (σ u) (σ v) := by
  rcases le_total u v with huv | hvu
  · simp only [renameEdge, orderedPair, min_eq_left huv, max_eq_right huv]
  · simpa only [renameEdge, orderedPair, min_eq_right hvu, max_eq_left hvu]
      using orderedPair_comm (σ v) (σ u)

theorem renameEdge_eq_iff (σ : Equiv.Perm Nat) (e q : Pair)
    (he : e.1 ≤ e.2) (hq : q.1 ≤ q.2) : renameEdge σ e = renameEdge σ q ↔ e = q := by
  constructor
  · intro h
    rcases (orderedPair_eq_iff _ _ _ _).mp h with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Prod.ext (σ.injective hu) (σ.injective hv)
    · have hu' := σ.injective hu
      have hv' := σ.injective hv
      exact Prod.ext (by omega) (by omega)
  · rintro rfl
    rfl

theorem boundaryEdges_ordered {cycle : List Nat} {e : Pair}
    (he : e ∈ boundaryEdges cycle) : e.1 ≤ e.2 := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
  exact min_le_max

private theorem getD_map_of_lt (cycle : List Nat) (σ : Equiv.Perm Nat)
    {i : Nat} (hi : i < cycle.length) :
    (cycle.map σ).getD i 0 = σ (cycle.getD i 0) := by
  rw [List.getD_eq_getElem (cycle.map σ) 0 (by simpa using hi),
    List.getD_eq_getElem cycle 0 hi, List.getElem_map]

theorem boundaryEdges_map (cycle : List Nat) (σ : Equiv.Perm Nat) :
    boundaryEdges (cycle.map σ) = (boundaryEdges cycle).map (renameEdge σ) := by
  simp only [boundaryEdges, List.length_map, List.map_map]
  apply List.map_congr_left
  intro i hi
  have hi' : i < cycle.length := List.mem_range.mp hi
  have hj' : (i + 1) % cycle.length < cycle.length := Nat.mod_lt _ (by omega)
  rw [getD_map_of_lt cycle σ hi', getD_map_of_lt cycle σ hj']
  exact (renameEdge_ordered σ _ _).symm

private theorem count_map_renameEdge (σ : Equiv.Perm Nat) (es : List Pair)
    (hs : ∀ e ∈ es, e.1 ≤ e.2) (q : Pair) (hq : q.1 ≤ q.2) :
    (es.map (renameEdge σ)).count (renameEdge σ q) = es.count q := by
  revert hs
  induction es with
  | nil => simp
  | cons e es ih =>
    intro hs
    have he : e.1 ≤ e.2 := hs e (by simp)
    have htail : ∀ p ∈ es, p.1 ≤ p.2 := fun p hp => hs p (by simp [hp])
    have hforward : (renameEdge σ e == renameEdge σ q) = (e == q) := by
      apply Bool.eq_iff_iff.mpr
      simpa only [beq_iff_eq] using renameEdge_eq_iff σ e q he hq
    have hbackward : (renameEdge σ q == renameEdge σ e) = (q == e) := by
      apply Bool.eq_iff_iff.mpr
      simpa only [beq_iff_eq] using renameEdge_eq_iff σ q e hq he
    simp only [List.map_cons, List.count_cons, hforward, hbackward, ih htail]

theorem boundary_count_map (cycle : List Nat) (σ : Equiv.Perm Nat) (u v : Nat) :
    (boundaryEdges (cycle.map σ)).count (orderedPair (σ u) (σ v)) =
      (boundaryEdges cycle).count (orderedPair u v) := by
  rw [boundaryEdges_map, ← renameEdge_ordered]
  exact count_map_renameEdge σ (boundaryEdges cycle)
    (fun e he => boundaryEdges_ordered he) (orderedPair u v) min_le_max

end Incidence

namespace FanTriangulation

open TriangulationSearch Incidence

theorem chain_map (σ : Equiv.Perm Nat) (a : Nat) (rest : List Nat) :
    chain (σ a) (rest.map σ) = (chain a rest).map (fun t => t.image σ) := by
  induction rest with
  | nil => simp [chain]
  | cons b rest ih =>
    cases rest with
    | nil => simp [chain]
    | cons c rest =>
      simp only [List.map_cons] at ih ⊢
      rw [chain, chain, List.map_cons, ih]
      simp

theorem face_map (σ : Equiv.Perm Nat) (cycle : List Nat) :
    face (cycle.map σ) = (face cycle).image (fun t => t.image σ) := by
  cases cycle with
  | nil => simp [face, faceList]
  | cons a rest =>
    simp only [face, List.map_cons, faceList, chain_map]
    ext t
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]

theorem edgeCount_image (σ : Equiv.Perm Nat) (P : TriangulationSearch.Complex) (u v : Nat) :
    edgeCount (P.image (fun t => t.image σ)) (σ u, σ v) = edgeCount P (u, v) := by
  unfold edgeCount edgeFaces
  rw [Finset.filter_image]
  have hfilter : (P.filter fun t => σ u ∈ t.image σ ∧ σ v ∈ t.image σ) =
      P.filter (fun t => u ∈ t ∧ v ∈ t) := by
    ext t
    simp [Finset.mem_image, σ.injective.eq_iff]
  rw [hfilter, Finset.card_image_of_injective _ (Finset.image_injective σ.injective)]

/-- A nodup face cycle is a permuted canonical index cycle. The ambient
permutation is constructed by extending its finite injective listing. -/
theorem exists_cycle_permutation (cycle : List Nat) (hn : cycle.Nodup) :
    ∃ σ : Equiv.Perm Nat, (List.range cycle.length).map σ = cycle := by
  have hinj : Function.Injective cycle.get := (List.nodup_iff_injective_get.mp hn)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun i : Fin cycle.length => i.val) cycle.get Fin.val_injective hinj
  refine ⟨σ, ?_⟩
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp only [List.getElem_map, List.getElem_range]
    exact hσ ⟨i, hi'⟩

/-- The small canonical fan has one incident triangle on each original
boundary edge, two on each inserted diagonal, and none otherwise. -/
theorem canonical_edge_profile {n : Nat} (h3 : 3 ≤ n) (h9 : n ≤ 9) :
    ∀ u v : Fin n, u ≠ v →
      (edgeCount (face (List.range n)) (u.val, v.val) = 0 ∧
        (boundaryEdges (List.range n)).count (orderedPair u.val v.val) = 0) ∨
      (edgeCount (face (List.range n)) (u.val, v.val) = 1 ∧
        (boundaryEdges (List.range n)).count (orderedPair u.val v.val) = 1) ∨
      (edgeCount (face (List.range n)) (u.val, v.val) = 2 ∧
        (boundaryEdges (List.range n)).count (orderedPair u.val v.val) = 0) := by
  interval_cases n <;> decide +kernel

theorem edge_profile_of_mem {cycle : List Nat}
    (hn : cycle.Nodup) (h3 : 3 ≤ cycle.length) (h9 : cycle.length ≤ 9)
    {u v : Nat} (hu : u ∈ cycle) (hv : v ∈ cycle) (hne : u ≠ v) :
    (edgeCount (face cycle) (u, v) = 0 ∧ (boundaryEdges cycle).count (orderedPair u v) = 0) ∨
      (edgeCount (face cycle) (u, v) = 1 ∧ (boundaryEdges cycle).count (orderedPair u v) = 1) ∨
      (edgeCount (face cycle) (u, v) = 2 ∧ (boundaryEdges cycle).count (orderedPair u v) = 0) := by
  obtain ⟨σ, hσ⟩ := exists_cycle_permutation cycle hn
  have hu' : u ∈ (List.range cycle.length).map σ := by simpa only [hσ] using hu
  have hv' : v ∈ (List.range cycle.length).map σ := by simpa only [hσ] using hv
  obtain ⟨i, hi, hiu⟩ := List.mem_map.mp hu'
  obtain ⟨j, hj, hjv⟩ := List.mem_map.mp hv'
  have hi' : i < cycle.length := List.mem_range.mp hi
  have hj' : j < cycle.length := List.mem_range.mp hj
  have hij : (⟨i, hi'⟩ : Fin cycle.length) ≠ ⟨j, hj'⟩ := by
    intro heq
    have hvalseq : i = j := congrArg Fin.val heq
    apply hne
    rw [← hiu, ← hjv, hvalseq]
  have hprofile := canonical_edge_profile h3 h9 ⟨i, hi'⟩ ⟨j, hj'⟩ hij
  have hcount : edgeCount (face cycle) (u, v) =
      edgeCount (face (List.range cycle.length)) (i, j) := by
    have hc := edgeCount_image σ (face (List.range cycle.length)) i j
    rw [← face_map, hσ, hiu, hjv] at hc
    exact hc
  have hboundary : (boundaryEdges cycle).count (orderedPair u v) =
      (boundaryEdges (List.range cycle.length)).count (orderedPair i j) := by
    simpa only [hσ, hiu, hjv] using boundary_count_map (List.range cycle.length) σ i j
  simpa only [hcount, hboundary] using hprofile

theorem edge_profile {cycle : List Nat}
    (hn : cycle.Nodup) (h3 : 3 ≤ cycle.length) (h9 : cycle.length ≤ 9)
    (u v : Nat) (hne : u ≠ v) :
    (edgeCount (face cycle) (u, v) = 0 ∧ (boundaryEdges cycle).count (orderedPair u v) = 0) ∨
      (edgeCount (face cycle) (u, v) = 1 ∧ (boundaryEdges cycle).count (orderedPair u v) = 1) ∨
      (edgeCount (face cycle) (u, v) = 2 ∧ (boundaryEdges cycle).count (orderedPair u v) = 0) := by
  by_cases hu : u ∈ cycle
  · by_cases hv : v ∈ cycle
    · exact edge_profile_of_mem hn h3 h9 hu hv hne
    · left
      constructor
      · apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro t ht
        obtain ⟨ht, _, hvt⟩ := Finset.mem_filter.mp ht
        exact hv (List.mem_toFinset.mp ((face_triangle cycle hn ht).2 hvt))
      · apply List.count_eq_zero.mpr
        intro he
        exact hv (boundaryEdges_ordered_endpoints he).2
  · left
    constructor
    · apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨ht, hut, _⟩ := Finset.mem_filter.mp ht
      exact hu (List.mem_toFinset.mp ((face_triangle cycle hn ht).2 hut))
    · apply List.count_eq_zero.mpr
      intro he
      exact hu (boundaryEdges_ordered_endpoints he).1

theorem edgeCount_sum {g : Incidence} (hw : g.WellFormed) (e : Pair) :
    edgeCount (complex g) e =
      ∑ f : Fin g.faces.length, edgeCount (face (g.faces.getD f.val [])) e := by
  unfold edgeCount edgeFaces complex
  rw [Finset.filter_biUnion]
  apply Finset.card_biUnion
  intro f _ k _ hne
  exact (distinct_faces_disjoint hw f k hne).mono
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)

theorem boundary_count_sum (g : Incidence) (e : Pair) :
    (∑ f : Fin g.faces.length, (boundaryEdges (g.faces.getD f.val [])).count e) =
      (allBoundaryEdges g).count e := by
  have hflat (cycles : List (List Nat)) :
      (cycles.flatMap boundaryEdges).count e =
        (cycles.map fun cycle => (boundaryEdges cycle).count e).sum := by
    induction cycles with
    | nil => simp
    | cons cycle cycles ih => simp [ih]
  rw [allBoundaryEdges, hflat]
  calc
    _ = ∑ f : Fin g.faces.length, (boundaryEdges g.faces[f.val]).count e := by
      apply Finset.sum_congr rfl
      intro f _
      rw [List.getD_eq_getElem g.faces [] f.isLt]
    _ = _ := Fin.sum_univ_fun_getElem g.faces (fun cycle => (boundaryEdges cycle).count e)

private theorem orderedPair_of_lt {e : Pair} (he : e.1 < e.2) :
    orderedPair e.1 e.2 = e := by
  rcases e with ⟨u, v⟩
  simp only [orderedPair, min_eq_left he.le, max_eq_right he.le]

private theorem face_edge_endpoints {cycle : List Nat} (hn : cycle.Nodup)
    {e : Pair} (hpos : 0 < edgeCount (face cycle) e) :
    e.1 ∈ cycle ∧ e.2 ∈ cycle := by
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
  obtain ⟨ht, hu, hv⟩ := Finset.mem_filter.mp ht
  have hsub := (face_triangle cycle hn ht).2
  exact ⟨List.mem_toFinset.mp (hsub hu), List.mem_toFinset.mp (hsub hv)⟩

/-- An original edge is never counted as a fan diagonal, even in a
different face containing its two endpoint labels. -/
theorem edgeCount_face_of_original {g : Incidence} (hw : g.WellFormed)
    (h9 : g.vertices ≤ 9) (f : Fin g.faces.length) {e : Pair} (he : e ∈ g.edges) :
    edgeCount (face (g.faces.getD f.val [])) e =
      (boundaryEdges (g.faces.getD f.val [])).count e := by
  have hlt := (hw.edge_endpoints he).1
  have hsort := orderedPair_of_lt hlt
  have hc := hw.cycle_at f
  have hp := edge_profile hc.2.1 hc.1 ((hw.cycle_length_le_vertices f).trans h9)
    e.1 e.2 (ne_of_lt hlt)
  rw [hsort] at hp
  rcases hp with ⟨hzero, hbzero⟩ | ⟨hone, hbone⟩ | ⟨htwo, hbzero⟩
  · exact hzero.trans hbzero.symm
  · exact hone.trans hbone.symm
  · obtain ⟨hu, hv⟩ := face_edge_endpoints hc.2.1 (htwo.symm ▸ (by decide : 0 < 2))
    have hnmem : orderedPair e.1 e.2 ∉ boundaryEdges (g.faces.getD f.val []) := by
      rw [hsort]
      exact List.count_eq_zero.mp hbzero
    exact False.elim (hw.diagonal_not_original_edge f hu hv (ne_of_lt hlt) hnmem
      (by simpa only [hsort] using he))

theorem original_edge_count_two {g : Incidence} (hw : g.WellFormed)
    (h9 : g.vertices ≤ 9) {e : Pair} (he : e ∈ g.edges) :
    edgeCount (complex g) e = 2 := by
  rw [edgeCount_sum hw]
  have heq : (∑ f : Fin g.faces.length, edgeCount (face (g.faces.getD f.val [])) e) =
      ∑ f : Fin g.faces.length, (boundaryEdges (g.faces.getD f.val [])).count e := by
    apply Finset.sum_congr rfl
    intro f _
    exact edgeCount_face_of_original hw h9 f he
  rw [heq, boundary_count_sum]
  exact hw.boundary_multiplicity he

/-- Different original faces cannot contribute the same new fan edge. -/
theorem new_edge_unique_parent {g : Incidence} (hw : g.WellFormed)
    {e : Pair} (hlt : e.1 < e.2) (hnew : e ∉ g.edges)
    (f k : Fin g.faces.length)
    (hf : 0 < edgeCount (face (g.faces.getD f.val [])) e)
    (hk : 0 < edgeCount (face (g.faces.getD k.val [])) e) : f = k := by
  by_contra hne
  obtain ⟨huf, hvf⟩ := face_edge_endpoints (hw.cycle_at f).2.1 hf
  obtain ⟨huk, hvk⟩ := face_edge_endpoints (hw.cycle_at k).2.1 hk
  have hb := (hw.common_pair f k hne huf huk hvf hvk (ne_of_lt hlt)).1
  exact hnew (by simpa only [orderedPair_of_lt hlt] using hw.boundary_edge_mem f hb)

/-- Every edge in the fan complex has exactly two incident triangles.
This is the closed-complex premise consumed by the normalized census. -/
theorem closed_edges {g : Incidence} (hw : g.WellFormed) (h9 : g.vertices ≤ 9) :
    ∀ e ∈ allEdges g.vertices,
      edgeCount (complex g) e = 0 ∨ edgeCount (complex g) e = 2 := by
  intro e he
  have hlt := (mem_allEdges.mp he).1
  by_cases horiginal : e ∈ g.edges
  · exact Or.inr (original_edge_count_two hw h9 horiginal)
  by_cases hzero : edgeCount (complex g) e = 0
  · exact Or.inl hzero
  have hpositive : 0 < edgeCount (complex g) e := Nat.pos_of_ne_zero hzero
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hpositive
  obtain ⟨ht, hut, hvt⟩ := Finset.mem_filter.mp ht
  obtain ⟨f, _, htf⟩ := Finset.mem_biUnion.mp ht
  have hfpositive : 0 < edgeCount (face (g.faces.getD f.val [])) e :=
    Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨htf, hut, hvt⟩⟩
  have hc := hw.cycle_at f
  have hp := edge_profile hc.2.1 hc.1 ((hw.cycle_length_le_vertices f).trans h9)
    e.1 e.2 (ne_of_lt hlt)
  rw [orderedPair_of_lt hlt] at hp
  have htwo : edgeCount (face (g.faces.getD f.val [])) e = 2 := by
    rcases hp with ⟨hz, _⟩ | ⟨_, hb⟩ | ⟨ht, _⟩
    · exact False.elim ((Nat.ne_of_gt hfpositive) hz)
    · have hbmem : e ∈ boundaryEdges (g.faces.getD f.val []) :=
        List.count_pos_iff.mp (hb.symm ▸ (by decide : 0 < 1))
      exact False.elim (horiginal (hw.boundary_edge_mem f hbmem))
    · exact ht
  have hothers (k : Fin g.faces.length) (hkf : k ≠ f) :
      edgeCount (face (g.faces.getD k.val [])) e = 0 := by
    by_contra hk
    exact hkf (new_edge_unique_parent hw hlt horiginal k f (Nat.pos_of_ne_zero hk) hfpositive)
  right
  rw [edgeCount_sum hw, Finset.sum_eq_single f]
  · exact htwo
  · intro k _ hkf
    exact hothers k hkf
  · simp

end FanTriangulation

end Ununfoldability.Vertex.Minima

end
