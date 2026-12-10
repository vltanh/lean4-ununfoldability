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

/-- The preceding and following original labels at a specified corner. -/
def CycleCorner (cycle : List Nat) (v a b : Nat) : Prop :=
  ∃ i < cycle.length, cycle.getD i 0 = v ∧
    cycle.getD ((i + cycle.length - 1) % cycle.length) 0 = a ∧
    cycle.getD ((i + 1) % cycle.length) 0 = b

private theorem cycle_getD_injective {cycle : List Nat} (hn : cycle.Nodup)
    {i j : Nat} (hi : i < cycle.length) (hj : j < cycle.length)
    (heq : cycle.getD i 0 = cycle.getD j 0) : i = j := by
  rw [List.getD_eq_get cycle 0 ⟨i, hi⟩, List.getD_eq_get cycle 0 ⟨j, hj⟩] at heq
  exact congrArg Fin.val (hn.injective_get heq)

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
