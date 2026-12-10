module

public import Ununfoldability.Vertex.PolygonBoundary
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Data.List.NodupEquivFin

@[expose] public section

noncomputable section

/-!
# Disjoint actual boundary arcs

An indexed boundary patch contains only original vertices and original
edges whose two endpoint indices belong to the indicated set. Simplicity
of the original polygon makes patches on disjoint index sets disjoint.
Finite chains and the chain crossing the list endpoint supply actual
continuous paths inside these patches. No polygon interior or cyclic hull
order is assumed. Uncompiled draft.
-/

namespace Ununfoldability.Vertex

open Set unitInterval

def polygonVertexAt (cycle : List Nat) (point : Nat → Plane) (i : Nat) : Plane :=
  point (cycle.getD i 0)

def indexedBoundaryPatch (cycle : List Nat) (point : Nat → Plane)
    (indices : Set Nat) : Set Plane :=
  {p | (∃ i < cycle.length, i ∈ indices ∧ p = polygonVertexAt cycle point i) ∨
    ∃ i < cycle.length, i ∈ indices ∧ (i + 1) % cycle.length ∈ indices ∧
      p ∈ polygonEdge cycle point i}

theorem SimplePolygonBoundary.index_vertex_injective
    {cycle : List Nat} {point : Nat → Plane}
    (h : SimplePolygonBoundary cycle point) {i j : Nat}
    (hi : i < cycle.length) (hj : j < cycle.length)
    (heq : polygonVertexAt cycle point i = polygonVertexAt cycle point j) : i = j := by
  have hlabels := h.vertex_inj
    (List.mem_toFinset.mpr (polygon_getD_mem cycle i hi))
    (List.mem_toFinset.mpr (polygon_getD_mem cycle j hj)) heq
  rw [List.getD_eq_get cycle 0 ⟨i, hi⟩, List.getD_eq_get cycle 0 ⟨j, hj⟩] at hlabels
  exact congrArg Fin.val (h.cycle_nodup.injective_get hlabels)

private theorem index_vertex_not_mem_edge
    {cycle : List Nat} {point : Nat → Plane}
    (h : SimplePolygonBoundary cycle point) {i j : Nat}
    (hi : i < cycle.length) (hj : j < cycle.length)
    (hij : i ≠ j) (hnext : i ≠ (j + 1) % cycle.length) :
    polygonVertexAt cycle point i ∉ polygonEdge cycle point j := by
  apply h.vertex_not_mem_edge (cycle.getD i 0) j
    (polygon_getD_mem cycle i hi) hj
  · intro heq
    exact hij (h.index_vertex_injective hi hj (congrArg point heq))
  · intro heq
    exact hnext (h.index_vertex_injective hi (Nat.mod_lt _ (by omega))
      (congrArg point heq))

private theorem patch_vertex_not_mem
    {cycle : List Nat} {point : Nat → Plane}
    (h : SimplePolygonBoundary cycle point) {K : Set Nat} {i : Nat}
    (hi : i < cycle.length) (hiK : i ∉ K) :
    polygonVertexAt cycle point i ∉ indexedBoundaryPatch cycle point K := by
  rintro (⟨j, hj, hjK, heq⟩ | ⟨j, hj, hjK, hnextK, hedge⟩)
  · have hij := h.index_vertex_injective hi hj heq
    exact hiK (by simpa only [hij] using hjK)
  · exact index_vertex_not_mem_edge h hi hj
      (fun hij => hiK (by simpa only [hij] using hjK))
      (fun hij => hiK (by simpa only [hij] using hnextK)) hedge

/-- Disjoint sets of original vertex indices determine disjoint actual
boundary patches, including endpoints and flat marked vertices. -/
theorem SimplePolygonBoundary.indexed_patches_disjoint
    {cycle : List Nat} {point : Nat → Plane}
    (h : SimplePolygonBoundary cycle point) {K L : Set Nat}
    (hKL : Disjoint K L) :
    Disjoint (indexedBoundaryPatch cycle point K) (indexedBoundaryPatch cycle point L) := by
  apply Set.disjoint_left.mpr
  intro p hpK hpL
  have hnotL (i : Nat) (hiK : i ∈ K) : i ∉ L :=
    fun hiL => Set.disjoint_left.mp hKL hiK hiL
  have hnotK (i : Nat) (hiL : i ∈ L) : i ∉ K :=
    fun hiK => Set.disjoint_left.mp hKL hiK hiL
  rcases hpK with ⟨i, hi, hiK, rfl⟩ | ⟨i, hi, hiK, hnextK, hpedge⟩
  · exact patch_vertex_not_mem h hi (hnotL i hiK) hpL
  rcases hpL with ⟨j, hj, hjL, rfl⟩ | ⟨j, hj, hjL, hnextL, hqedge⟩
  · exact patch_vertex_not_mem h hj (hnotK j hjL)
      (Or.inr ⟨i, hi, hiK, hnextK, hpedge⟩)
  have hij : i ≠ j := fun heq => hnotL i hiK (by simpa only [heq] using hjL)
  rcases h.edge_meet i hi j hj hij p hpedge hqedge with hpi | hpi
  · exact patch_vertex_not_mem h hi (hnotL i hiK)
      (by simpa only [polygonVertexAt, ← hpi] using
        (show p ∈ indexedBoundaryPatch cycle point L from
          Or.inr ⟨j, hj, hjL, hnextL, hqedge⟩))
  · exact patch_vertex_not_mem h (Nat.mod_lt _ (by omega)) (hnotL _ hnextK)
      (by simpa only [polygonVertexAt, ← hpi] using
        (show p ∈ indexedBoundaryPatch cycle point L from
          Or.inr ⟨j, hj, hjL, hnextL, hqedge⟩))

/-- A convex inequality valid at all permitted endpoints holds throughout
the actual boundary patch. Open halfspace inequalities are allowed. -/
theorem indexedBoundaryPatch_subset_of_convex
    (cycle : List Nat) (point : Nat → Plane) (K : Set Nat) {C : Set Plane}
    (hC : Convex ℝ C)
    (hvertices : ∀ i < cycle.length, i ∈ K → polygonVertexAt cycle point i ∈ C) :
    indexedBoundaryPatch cycle point K ⊆ C := by
  rintro p (⟨i, hi, hiK, rfl⟩ | ⟨i, hi, hiK, hnextK, hp⟩)
  · exact hvertices i hi hiK
  · exact hC.segment_subset (hvertices i hi hiK)
      (hvertices _ (Nat.mod_lt _ (by omega)) hnextK) hp

def polygonChain (point : Nat → Plane) (start : Nat) : Nat → Set Plane
  | 0 => {point start}
  | n + 1 => polygonChain point start n ∪ segment ℝ (point (start + n)) (point (start + n + 1))

theorem polygonChain_start (point : Nat → Plane) (start n : Nat) :
    point start ∈ polygonChain point start n := by
  induction n with
  | zero => rfl
  | succ n ih => exact Or.inl ih

theorem polygonChain_end (point : Nat → Plane) (start n : Nat) :
    point (start + n) ∈ polygonChain point start n := by
  cases n with
  | zero => simp [polygonChain]
  | succ n => exact Or.inr (right_mem_segment ℝ _ _)

theorem polygonChain_pathConnected (point : Nat → Plane) (start n : Nat) :
    IsPathConnected (polygonChain point start n) := by
  induction n with
  | zero => exact isPathConnected_singleton _
  | succ n ih =>
    exact ih.union ((convex_segment (𝕜 := ℝ) (point (start + n))
      (point (start + n + 1))).isPathConnected
      ⟨_, left_mem_segment ℝ _ _⟩)
      ⟨point (start + n), polygonChain_end point start n, left_mem_segment ℝ _ _⟩

theorem polygonChain_subset_patch (cycle : List Nat) (point : Nat → Plane)
    (K : Set Nat) (start n : Nat) (hbound : start + n < cycle.length)
    (hK : ∀ k, start ≤ k → k ≤ start + n → k ∈ K) :
    polygonChain (polygonVertexAt cycle point) start n ⊆ indexedBoundaryPatch cycle point K := by
  revert hbound hK
  induction n with
  | zero =>
    intro hbound hK
    intro p hp
    have hp' : p = polygonVertexAt cycle point start := hp
    exact Or.inl ⟨start, by omega, hK start le_rfl (by omega), hp'⟩
  | succ n ih =>
    intro hbound hK
    rintro p (hp | hp)
    · exact ih (by omega) (fun k hk hkn => hK k hk (by omega)) hp
    · refine Or.inr ⟨start + n, by omega, hK _ (by omega) (by omega), ?_, ?_⟩
      · rw [Nat.mod_eq_of_lt (by omega : start + n + 1 < cycle.length)]
        exact hK _ (by omega) (by omega)
      · simpa only [polygonEdge, polygonVertexAt,
          Nat.mod_eq_of_lt (by omega : start + n + 1 < cycle.length)] using hp

def polygonWrap (cycle : List Nat) (point : Nat → Plane) (first last : Nat) : Set Plane :=
  (polygonChain (polygonVertexAt cycle point) last (cycle.length - 1 - last) ∪
    segment ℝ (polygonVertexAt cycle point (cycle.length - 1))
      (polygonVertexAt cycle point 0)) ∪
    polygonChain (polygonVertexAt cycle point) 0 first

theorem polygonWrap_pathConnected (cycle : List Nat) (point : Nat → Plane)
    (first last : Nat) (hlast : last < cycle.length) :
    IsPathConnected (polygonWrap cycle point first last) := by
  have hsum : last + (cycle.length - 1 - last) = cycle.length - 1 := by omega
  have hend : polygonVertexAt cycle point (cycle.length - 1) ∈
      polygonChain (polygonVertexAt cycle point) last (cycle.length - 1 - last) := by
    simpa only [hsum] using
      polygonChain_end (polygonVertexAt cycle point) last (cycle.length - 1 - last)
  have hfirst := (polygonChain_pathConnected (polygonVertexAt cycle point) last
    (cycle.length - 1 - last)).union
    ((convex_segment (𝕜 := ℝ) (polygonVertexAt cycle point (cycle.length - 1))
      (polygonVertexAt cycle point 0)).isPathConnected ⟨_, left_mem_segment ℝ _ _⟩)
    ⟨_, hend, left_mem_segment ℝ _ _⟩
  exact hfirst.union (polygonChain_pathConnected (polygonVertexAt cycle point) 0 first)
    ⟨polygonVertexAt cycle point 0, Or.inr (right_mem_segment ℝ _ _),
      polygonChain_start _ _ _⟩

theorem polygonWrap_start (cycle : List Nat) (point : Nat → Plane) (first last : Nat) :
    polygonVertexAt cycle point last ∈ polygonWrap cycle point first last :=
  Or.inl (Or.inl (polygonChain_start _ _ _))

theorem polygonWrap_end (cycle : List Nat) (point : Nat → Plane) (first last : Nat) :
    polygonVertexAt cycle point first ∈ polygonWrap cycle point first last := by
  apply Or.inr
  simpa only [zero_add] using polygonChain_end (polygonVertexAt cycle point) 0 first

theorem polygonWrap_subset_patch (cycle : List Nat) (point : Nat → Plane)
    (K : Set Nat) (first last : Nat) (hfirst : first < cycle.length)
    (hlast : last < cycle.length)
    (hK : ∀ k < cycle.length, k ≤ first ∨ last ≤ k → k ∈ K) :
    polygonWrap cycle point first last ⊆ indexedBoundaryPatch cycle point K := by
  have hsum : last + (cycle.length - 1 - last) = cycle.length - 1 := by omega
  rintro p ((hp | hp) | hp)
  · exact polygonChain_subset_patch cycle point K last (cycle.length - 1 - last)
      (by omega) (fun k hk hkn => hK k (by omega) (Or.inr hk)) hp
  · have hn : 0 < cycle.length := by omega
    have hprev : cycle.length - 1 + 1 = cycle.length := by omega
    refine Or.inr ⟨cycle.length - 1, by omega,
      hK _ (by omega) (Or.inr (by omega)), ?_, ?_⟩
    · rw [hprev, Nat.mod_self]
      exact hK 0 hn (Or.inl (Nat.zero_le _))
    · simpa only [polygonEdge, polygonVertexAt, hprev, Nat.mod_self] using hp
  · exact polygonChain_subset_patch cycle point K 0 first (by omega)
      (fun k _ hk => hK k (by omega) (Or.inl (by omega))) hp

end Ununfoldability.Vertex

end
