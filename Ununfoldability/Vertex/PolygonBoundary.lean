module

public import Ununfoldability.Vertex.SupportStrip
public import Ununfoldability.Vertex.Minima.ResidualCertificate
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Data.List.GetD

@[expose] public section

noncomputable section

/-!
# Actual simple polygon boundaries

The primitive conditions below concern the original segments themselves:
distinct original vertices have distinct positions, and distinct boundary
edges intersect only at their endpoints. No support, corner, or unfolding
conclusion is included. Nonincident vertex-edge avoidance is a theorem of
these conditions.
-/

namespace Ununfoldability.Vertex

open Set

/-- The actual closed segment of an original cyclic boundary edge. -/
def polygonEdge (cycle : List Nat) (point : Nat → Plane) (i : Nat) : Set Plane :=
  segment ℝ (point (cycle.getD i 0))
    (point (cycle.getD ((i + 1) % cycle.length) 0))

def polygonBoundary (cycle : List Nat) (point : Nat → Plane) : Set Plane :=
  {p | ∃ i < cycle.length, p ∈ polygonEdge cycle point i}

/-- A finite simple closed polygonal boundary, allowing straight vertices.
The edge-intersection condition is symmetric because it is quantified over
both orders of the pair of edge indices. -/
structure SimplePolygonBoundary (cycle : List Nat) (point : Nat → Plane) : Prop where
  length_ge_three : 3 ≤ cycle.length
  cycle_nodup : cycle.Nodup
  vertex_inj : Set.InjOn point (cycle.toFinset : Set Nat)
  edge_meet : ∀ i < cycle.length, ∀ j < cycle.length, i ≠ j →
    ∀ p, p ∈ polygonEdge cycle point i → p ∈ polygonEdge cycle point j →
      p = point (cycle.getD i 0) ∨
        p = point (cycle.getD ((i + 1) % cycle.length) 0)

theorem polygon_getD_mem (cycle : List Nat) (i : Nat) (hi : i < cycle.length) :
    cycle.getD i 0 ∈ cycle := by
  rw [List.getD_eq_getElem cycle 0 hi]
  exact List.getElem_mem hi

theorem vertex_mem_polygonBoundary {cycle : List Nat} {point : Nat → Plane}
    {v : Nat} (hv : v ∈ cycle) : point v ∈ polygonBoundary cycle point := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hv
  have hget : cycle.getD i.val 0 = v := (List.getD_eq_get cycle 0 i).trans hi
  refine ⟨i.val, i.isLt, ?_⟩
  unfold polygonEdge
  rw [hget]
  exact left_mem_segment ℝ _ _

/-- A vertex not incident to an edge cannot lie anywhere on its closed
segment. This includes flat degeneracies and endpoints of other edges. -/
theorem SimplePolygonBoundary.vertex_not_mem_edge
    {cycle : List Nat} {point : Nat → Plane}
    (h : SimplePolygonBoundary cycle point) (v i : Nat)
    (hv : v ∈ cycle) (hi : i < cycle.length)
    (hleft : v ≠ cycle.getD i 0)
    (hright : v ≠ cycle.getD ((i + 1) % cycle.length) 0) :
    point v ∉ polygonEdge cycle point i := by
  intro hvi
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hv
  have hget : cycle.getD j.val 0 = v := (List.getD_eq_get cycle 0 j).trans hj
  have hij : i ≠ j.val := by
    intro heq
    apply hleft
    simpa only [heq] using hget.symm
  have hvj : point v ∈ polygonEdge cycle point j.val := by
    unfold polygonEdge
    rw [hget]
    exact left_mem_segment ℝ _ _
  rcases h.edge_meet i hi j.val j.isLt hij (point v) hvi hvj with heq | heq
  · exact hleft (h.vertex_inj (List.mem_toFinset.mpr hv)
      (List.mem_toFinset.mpr (polygon_getD_mem cycle i hi)) heq)
  · have hn : (i + 1) % cycle.length < cycle.length :=
      Nat.mod_lt _ (by omega)
    exact hright (h.vertex_inj (List.mem_toFinset.mpr hv)
      (List.mem_toFinset.mpr (polygon_getD_mem cycle _ hn)) heq)

/-- Reflection of the finite edge predicate into its actual oriented
endpoints, with an in-range original edge index. -/
theorem boundaryEdge_true_iff (cycle : List Nat) (u v : Nat) :
    Minima.boundaryEdge cycle u v = true ↔
      ∃ i < cycle.length,
        (cycle.getD i 0 = u ∧ cycle.getD ((i + 1) % cycle.length) 0 = v) ∨
        (cycle.getD i 0 = v ∧ cycle.getD ((i + 1) % cycle.length) 0 = u) := by
  simp [Minima.boundaryEdge, List.any_eq_true]

/-- The geometric nonincidence condition consumed by the residual
barycentric lemmas follows directly from a simple original boundary. -/
theorem SimplePolygonBoundary.vertex_not_mem_boundary_segment
    {cycle : List Nat} {point : Nat → Plane}
    (h : SimplePolygonBoundary cycle point) (v u w : Nat)
    (hv : v ∈ cycle) (hedge : Minima.boundaryEdge cycle u w = true)
    (hvu : v ≠ u) (hvw : v ≠ w) :
    point v ∉ segment ℝ (point u) (point w) := by
  obtain ⟨i, hi, hends⟩ := (boundaryEdge_true_iff cycle u w).mp hedge
  rcases hends with ⟨hu, hw⟩ | ⟨hw, hu⟩
  · simpa only [polygonEdge, hu, hw] using
      h.vertex_not_mem_edge v i hv hi (by simpa only [hu] using hvu)
        (by simpa only [hw] using hvw)
  · simpa only [polygonEdge, hu, hw, segment_symm ℝ (point w) (point u)] using
      h.vertex_not_mem_edge v i hv hi (by simpa only [hw] using hvw)
        (by simpa only [hu] using hvu)

/-- Original edges with four distinct endpoints are disjoint as closed
segments. In particular, a crossing at an unmarked point is excluded. -/
theorem SimplePolygonBoundary.disjoint_boundary_segments
    {cycle : List Nat} {point : Nat → Plane}
    (h : SimplePolygonBoundary cycle point) (u v w z : Nat)
    (hu : u ∈ cycle) (hv : v ∈ cycle)
    (huv : Minima.boundaryEdge cycle u v = true)
    (hwz : Minima.boundaryEdge cycle w z = true)
    (huw : u ≠ w) (huz : u ≠ z) (hvw : v ≠ w) (hvz : v ≠ z) :
    Disjoint (segment ℝ (point u) (point v)) (segment ℝ (point w) (point z)) := by
  obtain ⟨i, hi, hendsI⟩ := (boundaryEdge_true_iff cycle u v).mp huv
  obtain ⟨j, hj, hendsJ⟩ := (boundaryEdge_true_iff cycle w z).mp hwz
  have hij : i ≠ j := by
    intro heq
    subst j
    rcases hendsI with ⟨hIu, _⟩ | ⟨hIv, _⟩ <;>
      rcases hendsJ with ⟨hJw, _⟩ | ⟨hJz, _⟩
    · exact huw (hIu.symm.trans hJw)
    · exact huz (hIu.symm.trans hJz)
    · exact hvw (hIv.symm.trans hJw)
    · exact hvz (hIv.symm.trans hJz)
  have hedgeI : polygonEdge cycle point i = segment ℝ (point u) (point v) := by
    rcases hendsI with ⟨hIu, hIv⟩ | ⟨hIv, hIu⟩
    · simp only [polygonEdge, hIu, hIv]
    · simp only [polygonEdge, hIu, hIv, segment_symm ℝ (point v) (point u)]
  have hedgeJ : polygonEdge cycle point j = segment ℝ (point w) (point z) := by
    rcases hendsJ with ⟨hJw, hJz⟩ | ⟨hJz, hJw⟩
    · simp only [polygonEdge, hJw, hJz]
    · simp only [polygonEdge, hJw, hJz, segment_symm ℝ (point z) (point w)]
  apply Set.disjoint_left.mpr
  intro p hp hq
  have hends := h.edge_meet i hi j hj hij p
    (by simpa only [hedgeI] using hp) (by simpa only [hedgeJ] using hq)
  have hpends : p = point u ∨ p = point v := by
    rcases hendsI with ⟨hIu, hIv⟩ | ⟨hIv, hIu⟩
    · simpa only [hIu, hIv] using hends
    · simpa only [hIu, hIv, or_comm] using hends
  rcases hpends with rfl | rfl
  · exact h.vertex_not_mem_boundary_segment u w z hu hwz huw huz hq
  · exact h.vertex_not_mem_boundary_segment v w z hv hwz hvw hvz hq

/-- The preceding and following original labels at a specified corner. -/
def CycleCorner (cycle : List Nat) (v a b : Nat) : Prop :=
  ∃ i < cycle.length, cycle.getD i 0 = v ∧
    cycle.getD ((i + cycle.length - 1) % cycle.length) 0 = a ∧
    cycle.getD ((i + 1) % cycle.length) 0 = b

instance (cycle : List Nat) (v a b : Nat) : Decidable (CycleCorner cycle v a b) := by
  unfold CycleCorner
  infer_instance

private theorem cycle_getD_injective {cycle : List Nat} (hn : cycle.Nodup)
    {i j : Nat} (hi : i < cycle.length) (hj : j < cycle.length)
    (heq : cycle.getD i 0 = cycle.getD j 0) : i = j := by
  rw [List.getD_eq_get cycle 0 ⟨i, hi⟩, List.getD_eq_get cycle 0 ⟨j, hj⟩] at heq
  exact congrArg Fin.val (hn.injective_get heq)

/-- Every edge in the reversed list is an original edge with its two
endpoints exchanged. The closing edge is handled by the second case. -/
theorem reverse_boundary_edge_indices (cycle : List Nat) (i : Nat)
    (hi : i < cycle.length) :
    ∃ j < cycle.length,
      cycle.reverse.getD i 0 = cycle.getD ((j + 1) % cycle.length) 0 ∧
      cycle.reverse.getD ((i + 1) % cycle.reverse.length) 0 = cycle.getD j 0 := by
  have hn : 0 < cycle.length := by omega
  by_cases hnext : i + 1 < cycle.length
  · let j := cycle.length - 2 - i
    have hj : j < cycle.length := by dsimp [j]; omega
    have hjnext : j + 1 < cycle.length := by dsimp [j]; omega
    have hjvalue : j + 1 = cycle.length - 1 - i := by dsimp [j]; omega
    have hjvalue' : cycle.length - 1 - (i + 1) = j := by dsimp [j]; omega
    refine ⟨j, hj, ?_, ?_⟩
    · rw [List.getD_reverse i hi, Nat.mod_eq_of_lt hjnext, hjvalue]
    · rw [List.length_reverse, Nat.mod_eq_of_lt hnext,
        List.getD_reverse (i + 1) hnext, hjvalue']
  · have hinext : i + 1 = cycle.length := by omega
    have hiindex : cycle.length - 1 - i = 0 := by omega
    have hj : cycle.length - 1 < cycle.length := by omega
    refine ⟨cycle.length - 1, hj, ?_, ?_⟩
    · rw [List.getD_reverse i hi, hiindex,
        show cycle.length - 1 + 1 = cycle.length by omega, Nat.mod_self]
    · rw [List.length_reverse, hinext, Nat.mod_self, List.getD_reverse 0 hn]
      simp only [Nat.sub_zero]

theorem polygonBoundary_reverse_subset (cycle : List Nat) (point : Nat → Plane) :
    polygonBoundary cycle.reverse point ⊆ polygonBoundary cycle point := by
  rintro p ⟨i, hi, hp⟩
  have hi' : i < cycle.length := by simpa only [List.length_reverse] using hi
  obtain ⟨j, hj, hstart, hend⟩ := reverse_boundary_edge_indices cycle i hi'
  refine ⟨j, hj, ?_⟩
  simpa only [polygonEdge, hstart, hend,
    segment_symm ℝ (point (cycle.getD ((j + 1) % cycle.length) 0))
      (point (cycle.getD j 0))] using hp

theorem polygonBoundary_reverse (cycle : List Nat) (point : Nat → Plane) :
    polygonBoundary cycle.reverse point = polygonBoundary cycle point := by
  apply Set.Subset.antisymm (polygonBoundary_reverse_subset cycle point)
  simpa only [List.reverse_reverse] using polygonBoundary_reverse_subset cycle.reverse point

theorem SimplePolygonBoundary.reverse {cycle : List Nat} {point : Nat → Plane}
    (h : SimplePolygonBoundary cycle point) : SimplePolygonBoundary cycle.reverse point := by
  refine ⟨by simpa only [List.length_reverse] using h.length_ge_three,
    List.nodup_reverse.mpr h.cycle_nodup, ?_, ?_⟩
  · simpa only [List.toFinset_reverse] using h.vertex_inj
  · intro i hi k hk hik p hpi hpk
    have hi' : i < cycle.length := by simpa only [List.length_reverse] using hi
    have hk' : k < cycle.length := by simpa only [List.length_reverse] using hk
    obtain ⟨j, hj, hstart, hend⟩ := reverse_boundary_edge_indices cycle i hi'
    obtain ⟨l, hl, hstart', hend'⟩ := reverse_boundary_edge_indices cycle k hk'
    have hjl : j ≠ l := by
      intro heq
      apply hik
      apply cycle_getD_injective (List.nodup_reverse.mpr h.cycle_nodup) hi hk
      rw [hstart, hstart', heq]
    have hpj : p ∈ polygonEdge cycle point j := by
      simpa only [polygonEdge, hstart, hend,
        segment_symm ℝ (point (cycle.getD ((j + 1) % cycle.length) 0))
          (point (cycle.getD j 0))] using hpi
    have hpl : p ∈ polygonEdge cycle point l := by
      simpa only [polygonEdge, hstart', hend',
        segment_symm ℝ (point (cycle.getD ((l + 1) % cycle.length) 0))
          (point (cycle.getD l 0))] using hpk
    rcases h.edge_meet j hj l hl hjl p hpj hpl with heq | heq
    · exact Or.inr (by simpa only [hend] using heq)
    · exact Or.inl (by simpa only [hstart] using heq)

/-- Reversing a cycle exchanges the preceding and following neighbors. -/
theorem CycleCorner.reverse {cycle : List Nat} {v a b : Nat}
    (h : CycleCorner cycle v a b) : CycleCorner cycle.reverse v b a := by
  obtain ⟨i, hi, hv, ha, hb⟩ := h
  let n := cycle.length
  let j := n - 1 - i
  have hn : 0 < n := by dsimp [n]; omega
  have hi' : i < n := hi
  have hj : j < n := by dsimp [j]; omega
  have hjcenter : n - 1 - j = i := by dsimp [j]; omega
  have hjprev : (j + n - 1) % n < n := Nat.mod_lt _ hn
  have hjnext : (j + 1) % n < n := Nat.mod_lt _ hn
  have hprev : n - 1 - ((j + n - 1) % n) = (i + 1) % n := by
    by_cases hlast : i + 1 < n
    · have hjpos : 0 < j := by dsimp [j]; omega
      have hsum : j + n - 1 = (j - 1) + n := by omega
      have hsmall : j - 1 < n := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hsmall, Nat.mod_eq_of_lt hlast]
      dsimp [j]
      omega
    · have hilast : i + 1 = n := by omega
      have hjzero : j = 0 := by dsimp [j]; omega
      have hsmall : n - 1 < n := by omega
      rw [hjzero, zero_add, Nat.mod_eq_of_lt hsmall, hilast, Nat.mod_self]
      omega
  have hnext : n - 1 - ((j + 1) % n) = (i + n - 1) % n := by
    by_cases hi0 : i = 0
    · have hjlast : j + 1 = n := by dsimp [j]; omega
      have hsmall : n - 1 < n := by omega
      rw [hjlast, Nat.mod_self, Nat.sub_zero, hi0, zero_add,
        Nat.mod_eq_of_lt hsmall]
    · have hjsmall : j + 1 < n := by dsimp [j]; omega
      have hsum : i + n - 1 = (i - 1) + n := by omega
      have hsmall : i - 1 < n := by omega
      rw [Nat.mod_eq_of_lt hjsmall, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hsmall]
      dsimp [j]
      omega
  refine ⟨j, by simpa only [List.length_reverse] using hj, ?_, ?_, ?_⟩
  · rw [List.getD_reverse j hj, hjcenter]
    exact hv
  · rw [List.length_reverse, List.getD_reverse _ hjprev, hprev]
    exact hb
  · rw [List.length_reverse, List.getD_reverse _ hjnext, hnext]
    exact ha

private theorem cyclic_prev_next {n i : Nat} (hi : i < n) :
    (((i + 1) % n + n - 1) % n) = i := by
  by_cases hnext : i + 1 < n
  · rw [Nat.mod_eq_of_lt hnext]
    have heq : i + 1 + n - 1 = i + n := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have heq : i + 1 = n := by omega
    rw [heq, Nat.mod_self]
    simp only [zero_add]
    have hprev : n - 1 < n := by omega
    rw [Nat.mod_eq_of_lt hprev]
    omega

private theorem cyclic_next_prev {n i : Nat} (hi : i < n) :
    (((i + n - 1) % n + 1) % n) = i := by
  by_cases hi0 : i = 0
  · subst i
    have hn : 0 < n := by omega
    have hp : n - 1 < n := by omega
    simp only [zero_add, Nat.mod_eq_of_lt hp]
    have heq : n - 1 + 1 = n := by omega
    rw [heq, Nat.mod_self]
  · have heq : i + n - 1 = (i - 1) + n := by omega
    have hp : i - 1 < n := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hp]
    have heq' : i - 1 + 1 = i := by omega
    rw [heq', Nat.mod_eq_of_lt hi]

private theorem cyclic_prev_ne_next {n i : Nat} (hn : 3 ≤ n) (hi : i < n) :
    (i + n - 1) % n ≠ (i + 1) % n := by
  by_cases hi0 : i = 0
  · subst i
    have hp : n - 1 < n := by omega
    have hnext : 1 < n := by omega
    simp only [zero_add, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hnext]
    omega
  · have hprev : i + n - 1 = (i - 1) + n := by omega
    have hp : i - 1 < n := by omega
    rw [hprev, Nat.add_mod_right, Nat.mod_eq_of_lt hp]
    by_cases hnext : i + 1 < n
    · rw [Nat.mod_eq_of_lt hnext]
      omega
    · have heq : i + 1 = n := by omega
      rw [heq, Nat.mod_self]
      omega

private theorem cyclic_next_ne_self {n i : Nat} (hn : 2 ≤ n) (hi : i < n) :
    (i + 1) % n ≠ i := by
  by_cases hnext : i + 1 < n
  · rw [Nat.mod_eq_of_lt hnext]
    omega
  · have heq : i + 1 = n := by omega
    rw [heq, Nat.mod_self]
    omega

private theorem cyclic_next_next_ne_self {n i : Nat} (hn : 3 ≤ n) (hi : i < n) :
    (((i + 1) % n + 1) % n) ≠ i := by
  by_cases hnext : i + 1 < n
  · rw [Nat.mod_eq_of_lt hnext]
    by_cases hnext' : i + 1 + 1 < n
    · rw [Nat.mod_eq_of_lt hnext']
      omega
    · have heq : i + 1 + 1 = n := by omega
      rw [heq, Nat.mod_self]
      omega
  · have heq : i + 1 = n := by omega
    rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : 1 < n)]
    omega

/-- Distinct indices of a simple cycle of length at least three describe
distinct unordered boundary edges. -/
theorem boundary_index_pair_injective {cycle : List Nat}
    (hn : cycle.Nodup) (hlen : 3 ≤ cycle.length)
    {i j : Nat} (hi : i < cycle.length) (hj : j < cycle.length)
    (heq : ({cycle.getD i 0, cycle.getD ((i + 1) % cycle.length) 0} : Finset Nat) =
      {cycle.getD j 0, cycle.getD ((j + 1) % cycle.length) 0}) : i = j := by
  have heq' := congrArg (fun s : Finset Nat => (s : Set Nat)) heq
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.pair_eq_pair_iff] at heq'
  rcases heq' with ⟨hstart, _⟩ | ⟨hstart, hend⟩
  · exact cycle_getD_injective hn hi hj hstart
  · have hinext : (i + 1) % cycle.length < cycle.length := Nat.mod_lt _ (by omega)
    have hjnext : (j + 1) % cycle.length < cycle.length := Nat.mod_lt _ (by omega)
    have hij : i = (j + 1) % cycle.length := cycle_getD_injective hn hi hjnext hstart
    have hji : (i + 1) % cycle.length = j := cycle_getD_injective hn hinext hj hend
    exact False.elim (cyclic_next_next_ne_self hlen hi (by rw [hji, ← hij]))

/-- The original simplicity condition expressed using edge endpoint
labels instead of a chosen index of the boundary traversal. -/
theorem SimplePolygonBoundary.boundary_segments_meet
    {cycle : List Nat} {point : Nat → Plane} (h : SimplePolygonBoundary cycle point)
    (u v w z : Nat) (huv : Minima.boundaryEdge cycle u v = true)
    (hwz : Minima.boundaryEdge cycle w z = true)
    (hne : ({u, v} : Finset Nat) ≠ {w, z}) (p : Plane)
    (hp : p ∈ segment ℝ (point u) (point v))
    (hq : p ∈ segment ℝ (point w) (point z)) : p = point u ∨ p = point v := by
  obtain ⟨i, hi, hendsI⟩ := (boundaryEdge_true_iff cycle u v).mp huv
  obtain ⟨j, hj, hendsJ⟩ := (boundaryEdge_true_iff cycle w z).mp hwz
  have hsetI : ({cycle.getD i 0, cycle.getD ((i + 1) % cycle.length) 0} : Finset Nat) =
      {u, v} := by
    rcases hendsI with ⟨hIu, hIv⟩ | ⟨hIv, hIu⟩
    · rw [hIu, hIv]
    · rw [hIu, hIv, Finset.pair_comm]
  have hsetJ : ({cycle.getD j 0, cycle.getD ((j + 1) % cycle.length) 0} : Finset Nat) =
      {w, z} := by
    rcases hendsJ with ⟨hJw, hJz⟩ | ⟨hJz, hJw⟩
    · rw [hJw, hJz]
    · rw [hJw, hJz, Finset.pair_comm]
  have hij : i ≠ j := by
    intro heq
    apply hne
    have hsetJ' : ({cycle.getD i 0, cycle.getD ((i + 1) % cycle.length) 0} : Finset Nat) =
        {w, z} := by simpa only [heq] using hsetJ
    exact hsetI.symm.trans hsetJ'
  have hpi : p ∈ polygonEdge cycle point i := by
    rcases hendsI with ⟨hIu, hIv⟩ | ⟨hIv, hIu⟩
    · simpa only [polygonEdge, hIu, hIv] using hp
    · simpa only [polygonEdge, hIu, hIv, segment_symm ℝ (point v) (point u)] using hp
  have hpj : p ∈ polygonEdge cycle point j := by
    rcases hendsJ with ⟨hJw, hJz⟩ | ⟨hJz, hJw⟩
    · simpa only [polygonEdge, hJw, hJz] using hq
    · simpa only [polygonEdge, hJw, hJz, segment_symm ℝ (point z) (point w)] using hq
  have hends := h.edge_meet i hi j hj hij p hpi hpj
  rcases hendsI with ⟨hIu, hIv⟩ | ⟨hIv, hIu⟩
  · simpa only [hIu, hIv] using hends
  · simpa only [hIu, hIv, or_comm] using hends

/-- The two original edges incident to a corner are precisely the incoming
and outgoing edges, even when the corner straddles the list's endpoint. -/
theorem CycleCorner.incident_edge_endpoints {cycle : List Nat} {v a b : Nat}
    (hc : CycleCorner cycle v a b) (hn : cycle.Nodup)
    (i : Nat) (hi : i < cycle.length)
    (hincident : cycle.getD i 0 = v ∨
      cycle.getD ((i + 1) % cycle.length) 0 = v) :
    (cycle.getD i 0 = v ∧ cycle.getD ((i + 1) % cycle.length) 0 = b) ∨
      (cycle.getD i 0 = a ∧ cycle.getD ((i + 1) % cycle.length) 0 = v) := by
  obtain ⟨k, hk, hkv, hka, hkb⟩ := hc
  rcases hincident with hstart | hend
  · have hik : i = k := cycle_getD_injective hn hi hk (hstart.trans hkv.symm)
    exact Or.inl ⟨hstart, by simpa only [hik] using hkb⟩
  · have hnext : (i + 1) % cycle.length < cycle.length := Nat.mod_lt _ (by omega)
    have hnextk := cycle_getD_injective hn hnext hk (hend.trans hkv.symm)
    have hprev : (k + cycle.length - 1) % cycle.length = i := by
      rw [← hnextk]
      exact cyclic_prev_next hi
    exact Or.inr ⟨by simpa only [hprev] using hka, hend⟩

theorem CycleCorner.center_mem {cycle : List Nat} {v a b : Nat}
    (hc : CycleCorner cycle v a b) : v ∈ cycle := by
  obtain ⟨k, hk, hkv, _, _⟩ := hc
  simpa only [hkv] using polygon_getD_mem cycle k hk

theorem CycleCorner.neighbor_distinct {cycle : List Nat} {v a b : Nat}
    (hc : CycleCorner cycle v a b) (hn : cycle.Nodup) (hlen : 3 ≤ cycle.length) :
    a ≠ b := by
  intro hab
  obtain ⟨k, hk, _, hka, hkb⟩ := hc
  have hp : (k + cycle.length - 1) % cycle.length < cycle.length :=
    Nat.mod_lt _ (by omega)
  have hnext : (k + 1) % cycle.length < cycle.length := Nat.mod_lt _ (by omega)
  have heq := cycle_getD_injective hn hp hnext (hka.trans (hab.trans hkb.symm))
  exact cyclic_prev_ne_next hlen hk heq

theorem CycleCorner.center_distinct {cycle : List Nat} {v a b : Nat}
    (hc : CycleCorner cycle v a b) (hn : cycle.Nodup) (hlen : 3 ≤ cycle.length) :
    v ≠ a ∧ v ≠ b := by
  obtain ⟨k, hk, hkv, hka, hkb⟩ := hc
  have hp : (k + cycle.length - 1) % cycle.length < cycle.length :=
    Nat.mod_lt _ (by omega)
  have hnext : (k + 1) % cycle.length < cycle.length := Nat.mod_lt _ (by omega)
  constructor
  · intro hva
    have hprev := cycle_getD_injective hn hp hk (hka.trans (hva.symm.trans hkv.symm))
    have heq := cyclic_next_prev hk
    rw [hprev] at heq
    exact cyclic_next_ne_self (by omega) hk heq
  · intro hvb
    have heq := cycle_getD_injective hn hnext hk (hkb.trans (hvb.symm.trans hkv.symm))
    exact cyclic_next_ne_self (by omega) hk heq

theorem CycleCorner.preceding_mem {cycle : List Nat} {v a b : Nat}
    (hc : CycleCorner cycle v a b) : a ∈ cycle := by
  obtain ⟨k, hk, _, hka, _⟩ := hc
  have hp : (k + cycle.length - 1) % cycle.length < cycle.length :=
    Nat.mod_lt _ (by omega)
  simpa only [hka] using polygon_getD_mem cycle _ hp

theorem CycleCorner.following_mem {cycle : List Nat} {v a b : Nat}
    (hc : CycleCorner cycle v a b) : b ∈ cycle := by
  obtain ⟨k, hk, _, _, hkb⟩ := hc
  have hp : (k + 1) % cycle.length < cycle.length := Nat.mod_lt _ (by omega)
  simpa only [hkb] using polygon_getD_mem cycle _ hp

theorem CycleCorner.following_edge {cycle : List Nat} {v a b : Nat}
    (hc : CycleCorner cycle v a b) : Minima.boundaryEdge cycle v b = true := by
  obtain ⟨k, hk, hkv, _, hkb⟩ := hc
  exact (boundaryEdge_true_iff cycle v b).mpr ⟨k, hk, Or.inl ⟨hkv, hkb⟩⟩

theorem CycleCorner.preceding_edge {cycle : List Nat} {v a b : Nat}
    (hc : CycleCorner cycle v a b) : Minima.boundaryEdge cycle a v = true := by
  obtain ⟨k, hk, hkv, hka, _⟩ := hc
  have hp : (k + cycle.length - 1) % cycle.length < cycle.length :=
    Nat.mod_lt _ (by omega)
  refine (boundaryEdge_true_iff cycle a v).mpr ⟨_, hp, Or.inl ⟨hka, ?_⟩⟩
  rw [cyclic_next_prev hk]
  exact hkv

/-- Every original boundary edge at this vertex uses one of its two
cyclic neighbors. -/
theorem CycleCorner.boundary_neighbor {cycle : List Nat} {v a b w : Nat}
    (hc : CycleCorner cycle v a b) (hn : cycle.Nodup) (hwv : w ≠ v)
    (hedge : Minima.boundaryEdge cycle v w = true) : w = a ∨ w = b := by
  obtain ⟨i, hi, hends⟩ := (boundaryEdge_true_iff cycle v w).mp hedge
  rcases hends with ⟨hv, hw⟩ | ⟨hw, hv⟩
  · rcases hc.incident_edge_endpoints hn i hi (Or.inl hv) with
      ⟨_, hb⟩ | ⟨_, hv'⟩
    · exact Or.inr (hw.symm.trans hb)
    · exact False.elim (hwv (hw.symm.trans hv'))
  · rcases hc.incident_edge_endpoints hn i hi (Or.inr hv) with
      ⟨hv', _⟩ | ⟨ha, _⟩
    · exact False.elim (hwv (hw.symm.trans hv'))
    · exact Or.inl (hw.symm.trans ha)

end Ununfoldability.Vertex

end
