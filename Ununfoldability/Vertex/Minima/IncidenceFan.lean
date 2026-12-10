module

public import Ununfoldability.Vertex.Minima.Incidence
public import Ununfoldability.Vertex.Minima.TriangulationCertificate
public import Ununfoldability.Vertex.Noncrossing
public import Mathlib.Data.List.GetD
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Combinatorial fan subdivision of the original face cycles

The common-cell condition has two useful consequences: different faces
cannot contribute the same triangle, and a diagonal of one face cannot
already be an original edge. Fan subdivision therefore makes an ordinary
simple triangle complex on the original vertices. Its triangle count is
`2 * V - 4`, derived from the original incidence sums and Euler identity.

These are combinatorial subdivisions for census coverage. They do not cut
the geometric faces in an unfolding and do not require a concave face to
contain its fan diagonals. Uncompiled source draft.
-/

namespace Ununfoldability.Vertex.Minima

open scoped BigOperators

namespace Incidence

theorem orderedPair_comm (u v : Nat) : orderedPair u v = orderedPair v u := by
  simp [orderedPair, min_comm, max_comm]

theorem getD_mem_cycle (cycle : List Nat) {i : Nat} (hi : i < cycle.length) :
    cycle.getD i 0 ∈ cycle := by
  rw [List.getD_eq_getElem cycle 0 hi]
  exact List.getElem_mem hi

theorem boundaryEdges_endpoints {cycle : List Nat} {e : Pair}
    (he : e ∈ boundaryEdges cycle) : e.1 ∈ cycle ∧ e.2 ∈ cycle := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
  have hi' : i < cycle.length := List.mem_range.mp hi
  have hj' : (i + 1) % cycle.length < cycle.length := Nat.mod_lt _ (by omega)
  have hu := getD_mem_cycle cycle hi'
  have hv := getD_mem_cycle cycle hj'
  rcases le_total (cycle.getD i 0) (cycle.getD ((i + 1) % cycle.length) 0) with h | h
  · simpa only [orderedPair, min_eq_left h, max_eq_right h] using And.intro hu hv
  · simpa only [orderedPair, min_eq_right h, max_eq_left h] using And.intro hv hu

theorem boundaryEdges_ordered_endpoints {cycle : List Nat} {u v : Nat}
    (he : orderedPair u v ∈ boundaryEdges cycle) : u ∈ cycle ∧ v ∈ cycle := by
  have h := boundaryEdges_endpoints he
  rcases le_total u v with huv | hvu
  · simpa only [orderedPair, min_eq_left huv, max_eq_right huv] using h
  · have h' : v ∈ cycle ∧ u ∈ cycle := by
      simpa only [orderedPair, min_eq_right hvu, max_eq_left hvu] using h
    exact h'.symm

theorem commonVertices_toFinset (first second : List Nat) :
    (commonVertices first second).toFinset = first.toFinset ∩ second.toFinset := by
  ext v
  simp [commonVertices]

/-- Any two distinct common labels are the common boundary edge. The
common-cell rule rules out a diagonal shared by two different faces. -/
theorem FacePairValid.common_pair {first second : List Nat}
    (h : FacePairValid first second) {u v : Nat}
    (hu : u ∈ first) (hu' : u ∈ second)
    (hv : v ∈ first) (hv' : v ∈ second) (hne : u ≠ v) :
    orderedPair u v ∈ boundaryEdges first ∧ orderedPair u v ∈ boundaryEdges second := by
  let common := commonVertices first second
  have hum : u ∈ common := by simp [common, commonVertices, hu, hu']
  have hvm : v ∈ common := by simp [common, commonVertices, hv, hv']
  have hsub : ({u, v} : Finset Nat) ⊆ common.toFinset := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact List.mem_toFinset.mpr hum
    · have hxeq : x = v := Finset.mem_singleton.mp hx
      subst x
      exact List.mem_toFinset.mpr hvm
  have hcard := Finset.card_le_card hsub
  have hlen := List.toFinset_card_le common
  have hpair : ({u, v} : Finset Nat).card = 2 := by simp [hne]
  have hupper : common.length ≤ 2 := h.1
  have heq : common.length = 2 := by omega
  obtain ⟨x, y, hxy⟩ := List.length_eq_two.mp heq
  have huxy : u = x ∨ u = y := by simpa only [hxy, List.mem_cons,
    List.not_mem_nil, or_false] using hum
  have hvxy : v = x ∨ v = y := by simpa only [hxy, List.mem_cons,
    List.not_mem_nil, or_false] using hvm
  have hboundary : orderedPair x y ∈ boundaryEdges first ∧
      orderedPair x y ∈ boundaryEdges second := by
    have hh := h.2 heq
    change orderedPair (common.getD 0 0) (common.getD 1 0) ∈ boundaryEdges first ∧
      orderedPair (common.getD 0 0) (common.getD 1 0) ∈ boundaryEdges second at hh
    simpa [hxy, List.getD_eq_getElem?_getD] using hh
  rcases huxy with rfl | rfl <;> rcases hvxy with rfl | rfl
  · exact False.elim (hne rfl)
  · exact hboundary
  · simpa only [orderedPair_comm v u] using hboundary
  · exact False.elim (hne rfl)

theorem FacePairValid.common_card_le_two {first second : List Nat}
    (h : FacePairValid first second) (hn : first.Nodup) :
    (first.toFinset ∩ second.toFinset).card ≤ 2 := by
  rw [← commonVertices_toFinset]
  have hc : (commonVertices first second).Nodup := hn.filter _
  rw [List.toFinset_card_of_nodup hc]
  exact h.1

theorem WellFormed.cycle_at {g : Incidence} (h : WellFormed g)
    (f : Fin g.faces.length) :
    3 ≤ (g.faces.getD f.val []).length ∧
      (g.faces.getD f.val []).Nodup ∧
      ∀ v ∈ g.faces.getD f.val [], v < g.vertices := by
  have hf := h.face_cycle (List.getElem_mem f.isLt)
  simpa only [List.getD_eq_getElem g.faces [] f.isLt] using hf

theorem WellFormed.cycle_length_le_vertices {g : Incidence} (h : WellFormed g)
    (f : Fin g.faces.length) : (g.faces.getD f.val []).length ≤ g.vertices := by
  have hsub : (g.faces.getD f.val []).toFinset ⊆ Finset.range g.vertices := by
    intro v hv
    exact Finset.mem_range.mpr ((h.cycle_at f).2.2 v (List.mem_toFinset.mp hv))
  have hc := Finset.card_le_card hsub
  simpa only [List.toFinset_card_of_nodup (h.cycle_at f).2.1, Finset.card_range] using hc

theorem WellFormed.boundary_edge_mem {g : Incidence} (h : WellFormed g)
    (f : Fin g.faces.length) {e : Pair}
    (he : e ∈ boundaryEdges (g.faces.getD f.val [])) : e ∈ g.edges := by
  apply h.2.2.2.1 e
  apply List.mem_flatMap.mpr
  refine ⟨g.faces.getD f.val [], ?_, he⟩
  rw [List.getD_eq_getElem g.faces [] f.isLt]
  exact List.getElem_mem f.isLt

theorem WellFormed.common_card_le_two {g : Incidence} (h : WellFormed g)
    (f k : Fin g.faces.length) (hne : f ≠ k) :
    ((g.faces.getD f.val []).toFinset ∩ (g.faces.getD k.val []).toFinset).card ≤ 2 := by
  have hval : f.val ≠ k.val := fun heq => hne (Fin.ext heq)
  rcases lt_or_gt_of_ne hval with hfk | hkf
  · exact (h.face_pair f k hfk).common_card_le_two (h.cycle_at f).2.1
  · simpa only [Finset.inter_comm] using
      (h.face_pair k f hkf).common_card_le_two (h.cycle_at k).2.1

theorem WellFormed.common_pair {g : Incidence} (h : WellFormed g)
    (f k : Fin g.faces.length) (hne : f ≠ k) {u v : Nat}
    (huf : u ∈ g.faces.getD f.val []) (huk : u ∈ g.faces.getD k.val [])
    (hvf : v ∈ g.faces.getD f.val []) (hvk : v ∈ g.faces.getD k.val [])
    (huv : u ≠ v) :
    orderedPair u v ∈ boundaryEdges (g.faces.getD f.val []) ∧
      orderedPair u v ∈ boundaryEdges (g.faces.getD k.val []) := by
  have hval : f.val ≠ k.val := fun heq => hne (Fin.ext heq)
  rcases lt_or_gt_of_ne hval with hfk | hkf
  · exact (h.face_pair f k hfk).common_pair huf huk hvf hvk huv
  · exact ((h.face_pair k f hkf).common_pair huk huf hvk hvf huv).symm

/-- Every original edge occurs on at least one actual face boundary. -/
theorem WellFormed.edge_on_face {g : Incidence} (h : WellFormed g)
    {e : Pair} (he : e ∈ g.edges) :
    ∃ f : Fin g.faces.length, e ∈ boundaryEdges (g.faces.getD f.val []) := by
  have hpos : 0 < (allBoundaryEdges g).count e := by rw [h.boundary_multiplicity he]; omega
  have hmem : e ∈ allBoundaryEdges g := List.count_pos_iff.mp hpos
  obtain ⟨cycle, hcycle, hecycle⟩ := List.mem_flatMap.mp hmem
  obtain ⟨f, hf⟩ := List.mem_iff_get.mp hcycle
  refine ⟨f, ?_⟩
  simpa only [List.getD_eq_get, hf] using hecycle

/-- A pair of nonadjacent original face vertices is a new edge whenever
it is inserted by a combinatorial subdivision. -/
theorem WellFormed.diagonal_not_original_edge {g : Incidence} (h : WellFormed g)
    (f : Fin g.faces.length) {u v : Nat}
    (hu : u ∈ g.faces.getD f.val []) (hv : v ∈ g.faces.getD f.val [])
    (hne : u ≠ v) (hboundary : orderedPair u v ∉ boundaryEdges (g.faces.getD f.val [])) :
    orderedPair u v ∉ g.edges := by
  intro hedge
  obtain ⟨k, hek⟩ := h.edge_on_face hedge
  have hfk : f ≠ k := by
    intro heq
    subst k
    exact hboundary hek
  obtain ⟨huk, hvk⟩ := boundaryEdges_ordered_endpoints hek
  exact hboundary (h.common_pair f k hfk hu huk hv hvk hne).1

/-- In particular, a diagonal introduced in one face cannot occur in any
other original face, even as another possible diagonal. -/
theorem WellFormed.diagonal_unique_face {g : Incidence} (h : WellFormed g)
    (f k : Fin g.faces.length) (hfk : f ≠ k) {u v : Nat}
    (hu : u ∈ g.faces.getD f.val []) (hv : v ∈ g.faces.getD f.val [])
    (hne : u ≠ v) (hboundary : orderedPair u v ∉ boundaryEdges (g.faces.getD f.val [])) :
    ¬ (u ∈ g.faces.getD k.val [] ∧ v ∈ g.faces.getD k.val []) := by
  rintro ⟨huk, hvk⟩
  exact hboundary (h.common_pair f k hfk hu huk hv hvk hne).1

end Incidence

namespace FanTriangulation

open TriangulationSearch

/-- Consecutive triangles in a fan with its fixed first vertex. -/
def chain (a : Nat) : List Nat → List Triangle
  | b :: c :: rest => {a, b, c} :: chain a (c :: rest)
  | _ => []

def faceList : List Nat → List Triangle
  | [] => []
  | a :: rest => chain a rest

def face (cycle : List Nat) : TriangulationSearch.Complex := (faceList cycle).toFinset

/-- The subdivision retains the original vertex labels and only subdivides
the combinatorial face cells used by the catalogue argument. -/
def complex (g : Incidence) : TriangulationSearch.Complex :=
  Finset.univ.biUnion fun f : Fin g.faces.length => face (g.faces.getD f.val [])

theorem chain_length (a : Nat) (rest : List Nat) :
    (chain a rest).length = rest.length - 1 := by
  induction rest with
  | nil => simp [chain]
  | cons b rest ih =>
    cases rest with
    | nil => simp [chain]
    | cons c rest =>
      rw [chain, List.length_cons, ih]
      simp only [List.length_cons]
      omega

theorem faceList_length (cycle : List Nat) :
    (faceList cycle).length = cycle.length - 2 := by
  cases cycle with
  | nil => simp [faceList]
  | cons a rest =>
    rw [faceList, chain_length]
    simp only [List.length_cons]
    omega

theorem chain_subset (a : Nat) (rest : List Nat) {t : Triangle}
    (ht : t ∈ chain a rest) : t ⊆ (a :: rest).toFinset := by
  revert t
  induction rest with
  | nil => simp [chain]
  | cons b rest ih =>
    intro t ht
    cases rest with
    | nil => simp [chain] at ht
    | cons c rest =>
      rcases List.mem_cons.mp ht with rfl | ht
      · intro v hv
        simpa only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
          Finset.mem_singleton] using
          (show v = a ∨ v = b ∨ v = c ∨ v ∈ rest.toFinset from by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            tauto)
      · intro v hv
        have hmem := ih ht hv
        simp only [List.toFinset_cons, Finset.mem_insert] at hmem ⊢
        tauto

theorem chain_nodup (a : Nat) (rest : List Nat) (hn : (a :: rest).Nodup) :
    (chain a rest).Nodup := by
  revert hn
  induction rest with
  | nil => simp [chain]
  | cons b rest ih =>
    intro hn
    cases rest with
    | nil => simp [chain]
    | cons c rest =>
      obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hn
      obtain ⟨hb, htail⟩ := List.nodup_cons.mp hrest
      have hn' : (a :: c :: rest).Nodup :=
        List.nodup_cons.mpr ⟨fun h => ha (List.mem_cons_of_mem b h), htail⟩
      rw [chain, List.nodup_cons]
      refine ⟨?_, ih hn'⟩
      intro ht
      have hmem := chain_subset a (c :: rest) ht (by simp : b ∈ ({a, b, c} : Triangle))
      have hab : b ≠ a := by
        intro heq
        exact ha (by simp [heq])
      have hnot : b ∉ (a :: c :: rest).toFinset := by
        simpa only [List.mem_toFinset, List.mem_cons, not_or] using And.intro hab hb
      exact hnot hmem

theorem chain_card_three (a : Nat) (rest : List Nat) (hn : (a :: rest).Nodup)
    {t : Triangle} (ht : t ∈ chain a rest) : t.card = 3 := by
  revert hn t
  induction rest with
  | nil => simp [chain]
  | cons b rest ih =>
    intro hn t ht
    cases rest with
    | nil => simp [chain] at ht
    | cons c rest =>
      obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hn
      obtain ⟨hb, htail⟩ := List.nodup_cons.mp hrest
      have hn' : (a :: c :: rest).Nodup :=
        List.nodup_cons.mpr ⟨fun h => ha (List.mem_cons_of_mem b h), htail⟩
      rcases List.mem_cons.mp ht with rfl | ht
      · have hab : a ≠ b := fun heq => ha (by simp [heq])
        have hac : a ≠ c := fun heq => ha (by simp [heq])
        have hbc : b ≠ c := fun heq => hb (by simp [heq])
        simp [hab, hac, hbc]
      · exact ih hn' ht

theorem faceList_nodup (cycle : List Nat) (hn : cycle.Nodup) :
    (faceList cycle).Nodup := by
  cases cycle with
  | nil => simp [faceList]
  | cons a rest => exact chain_nodup a rest hn

theorem face_card (cycle : List Nat) (hn : cycle.Nodup) :
    (face cycle).card = cycle.length - 2 := by
  rw [face, List.toFinset_card_of_nodup (faceList_nodup cycle hn), faceList_length]

theorem face_triangle (cycle : List Nat) (hn : cycle.Nodup)
    {t : Triangle} (ht : t ∈ face cycle) :
    t.card = 3 ∧ t ⊆ cycle.toFinset := by
  have ht' : t ∈ faceList cycle := List.mem_toFinset.mp ht
  cases cycle with
  | nil => simp [faceList] at ht'
  | cons a rest => exact ⟨chain_card_three a rest hn ht', chain_subset a rest ht'⟩

theorem distinct_faces_disjoint {g : Incidence} (hw : g.WellFormed)
    (f k : Fin g.faces.length) (hne : f ≠ k) :
    Disjoint (face (g.faces.getD f.val [])) (face (g.faces.getD k.val [])) := by
  apply Finset.disjoint_left.mpr
  intro t htf htk
  have hf := face_triangle _ (hw.cycle_at f).2.1 htf
  have hk := face_triangle _ (hw.cycle_at k).2.1 htk
  have hsub : t ⊆ (g.faces.getD f.val []).toFinset ∩ (g.faces.getD k.val []).toFinset :=
    fun v hv => Finset.mem_inter.mpr ⟨hf.2 hv, hk.2 hv⟩
  have hcard := Finset.card_le_card hsub
  have hupper := hw.common_card_le_two f k hne
  omega

/-- Every fan triangle has three distinct bounded original labels. -/
theorem complex_subset_triangles {g : Incidence} (hw : g.WellFormed) :
    complex g ⊆ triangles g.vertices := by
  intro t ht
  obtain ⟨f, _, htf⟩ := Finset.mem_biUnion.mp ht
  have htriangle := face_triangle _ (hw.cycle_at f).2.1 htf
  apply Finset.mem_powersetCard.mpr
  refine ⟨?_, htriangle.1⟩
  intro v hv
  exact Finset.mem_range.mpr ((hw.cycle_at f).2.2 v
    (List.mem_toFinset.mp (htriangle.2 hv)))

/-- A triangle remembers its unique original parent face. -/
theorem exists_unique_parent {g : Incidence} (hw : g.WellFormed)
    {t : Triangle} (ht : t ∈ complex g) :
    ∃! f : Fin g.faces.length, t ∈ face (g.faces.getD f.val []) := by
  obtain ⟨f, _, htf⟩ := Finset.mem_biUnion.mp ht
  refine ⟨f, htf, ?_⟩
  intro k htk
  by_contra hne
  exact Finset.disjoint_left.mp (distinct_faces_disjoint hw k f hne) htk htf

/-- The exact fan-triangle count follows from the original face degrees
and Euler identity; a census or triangulation theorem is not assumed. -/
theorem complex_card {g : Incidence} (hw : g.WellFormed) :
    (complex g).card = 2 * g.vertices - 4 := by
  have hdisjoint : (Set.univ : Set (Fin g.faces.length)).PairwiseDisjoint
      (fun f : Fin g.faces.length => face (g.faces.getD f.val [])) := by
    intro f _ k _ hne
    exact distinct_faces_disjoint hw f k hne
  have hcard : (complex g).card =
      ∑ f : Fin g.faces.length, ((g.faces.getD f.val []).length - 2) := by
    rw [complex, Finset.card_biUnion (by simpa using hdisjoint)]
    apply Finset.sum_congr rfl
    intro f _
    exact face_card _ (hw.cycle_at f).2.1
  have hsum : (∑ f : Fin g.faces.length, (g.faces.getD f.val []).length) =
      2 * g.edges.length := (g.counts hw).face_sum
  have hminus : (∑ f : Fin g.faces.length, ((g.faces.getD f.val []).length - 2)) =
      2 * g.edges.length - 2 * g.faces.length := by
    rw [Finset.sum_tsub_distrib]
    · simp only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_id, Nat.mul_comm _ 2]
    · intro f _
      have hlen := (hw.cycle_at f).1
      omega
  rw [hcard, hminus]
  have heuler := hw.euler
  omega

end FanTriangulation

end Ununfoldability.Vertex.Minima
