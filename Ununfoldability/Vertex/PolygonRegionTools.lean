module

public import Ununfoldability.Vertex.PolygonRegion
public import Ununfoldability.Vertex.SevenFacePentagon
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

noncomputable section

/-!
# Elementary construction tools for explicit polygon regions

Vertical perturbations detect strict inequalities at interior points.
Overlapping convex chambers supply connected interiors. Relabeling keeps
the same actual boundary segments and filled region. All three operations
prove the geometric properties used by PolygonRegion. Uncompiled draft.
-/

namespace Ununfoldability.Vertex

open Set
open scoped BigOperators

theorem interior_lt_vertical_bound {S : Set Plane} (F : ℝ → ℝ)
    (hS : ∀ p ∈ S, p.2 ≤ F p.1) {p : Plane} (hp : p ∈ interior S) :
    p.2 < F p.1 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  let q : Plane := (p.1, p.2 + ε / 2)
  have hqdist : dist q p < ε := by
    dsimp [q]
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    rw [sub_self, abs_zero, show (p.2 + ε / 2) - p.2 = ε / 2 by ring,
      abs_of_pos (by linarith : 0 < ε / 2), max_eq_right (by linarith : 0 ≤ ε / 2)]
    linarith
  have hq := hS q (interior_subset (hball hqdist))
  change p.2 + ε / 2 ≤ F p.1 at hq
  linarith

theorem vertical_bound_lt_interior {S : Set Plane} (F : ℝ → ℝ)
    (hS : ∀ p ∈ S, F p.1 ≤ p.2) {p : Plane} (hp : p ∈ interior S) :
    F p.1 < p.2 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  let q : Plane := (p.1, p.2 - ε / 2)
  have hqdist : dist q p < ε := by
    dsimp [q]
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    rw [sub_self, abs_zero, show (p.2 - ε / 2) - p.2 = -(ε / 2) by ring,
      abs_neg, abs_of_pos (by linarith : 0 < ε / 2),
      max_eq_right (by linarith : 0 ≤ ε / 2)]
    linarith
  have hq := hS q (interior_subset (hball hqdist))
  change F p.1 ≤ p.2 - ε / 2 at hq
  linarith

theorem interior_union_connected_of_convex_chambers {A B : Set Plane}
    (hAc : Convex ℝ A) (hBc : Convex ℝ B)
    (hA : closure (interior A) = A) (hB : closure (interior B) = B)
    (hmeet : (interior A ∩ interior B).Nonempty) :
    IsConnected (interior (A ∪ B)) := by
  have hAi := hAc.interior.isConnected (hmeet.mono Set.inter_subset_left)
  have hBi := hBc.interior.isConnected (hmeet.mono Set.inter_subset_right)
  apply (IsConnected.union hmeet hAi hBi).subset_closure
  · rintro p (hp | hp)
    · exact interior_mono Set.subset_union_left hp
    · exact interior_mono Set.subset_union_right hp
  · rw [closure_union, hA, hB]
    exact interior_subset

theorem three_combo_mem_convexHull {S : Set Plane} {p q r : Plane}
    (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S)
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = 1) :
    a • p + b • q + c • r ∈ convexHull ℝ S := by
  let z : Fin 3 → Plane := ![p, q, r]
  let w : Fin 3 → ℝ := ![a, b, c]
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
    intro i _
    fin_cases i <;> assumption
  have hwSum : ∑ i : Fin 3, w i = 1 := by
    simpa [w, Fin.sum_univ_succ, add_assoc] using hsum
  have hz : ∀ i ∈ (Finset.univ : Finset (Fin 3)), z i ∈ convexHull ℝ S := by
    intro i _
    apply subset_convexHull ℝ
    fin_cases i <;> assumption
  have hm := (convex_convexHull ℝ S).sum_mem hw hwSum hz
  simpa [w, z, Fin.sum_univ_succ, add_assoc] using hm

def verticalScale (s : ℝ) (hs : s ≠ 0) : Plane ≃ᵃ[ℝ] Plane :=
  LinearEquiv.toAffineEquiv {
    toFun p := (p.1, s * p.2)
    invFun p := (p.1, p.2 / s)
    left_inv p := by apply Prod.ext <;> dsimp <;> field_simp [hs]
    right_inv p := by apply Prod.ext <;> dsimp <;> field_simp [hs]
    map_add' p q := by apply Prod.ext <;> dsimp <;> ring
    map_smul' r p := by apply Prod.ext <;> dsimp <;> ring }

@[simp] theorem verticalScale_apply (s : ℝ) (hs : s ≠ 0) (p : Plane) :
    verticalScale s hs p = (p.1, s * p.2) := rfl

theorem polygonEdge_eq_of_index_match {first second : List Nat}
    {point firstPoint : Nat → Plane}
    (hlen : second.length = first.length)
    (hpoint : ∀ i < second.length, point (second.getD i 0) = firstPoint (first.getD i 0))
    (i : Nat) (hi : i < second.length) :
    polygonEdge second point i = polygonEdge first firstPoint i := by
  have hn : (i + 1) % second.length < second.length := Nat.mod_lt _ (by omega)
  unfold polygonEdge
  congr 1
  · exact hpoint i hi
  · simpa only [hlen] using hpoint ((i + 1) % second.length) hn

theorem polygonBoundary_eq_of_index_match {first second : List Nat}
    {point firstPoint : Nat → Plane}
    (hlen : second.length = first.length)
    (hpoint : ∀ i < second.length, point (second.getD i 0) = firstPoint (first.getD i 0)) :
    polygonBoundary second point = polygonBoundary first firstPoint := by
  ext p
  constructor
  · rintro ⟨i, hi, hp⟩
    exact ⟨i, by omega, (polygonEdge_eq_of_index_match hlen hpoint i hi) ▸ hp⟩
  · rintro ⟨i, hi, hp⟩
    have hi' : i < second.length := by omega
    exact ⟨i, hi', (polygonEdge_eq_of_index_match hlen hpoint i hi').symm ▸ hp⟩

theorem vertex_image_eq_of_index_match {first second : List Nat}
    {point firstPoint : Nat → Plane}
    (hlen : second.length = first.length)
    (hpoint : ∀ i < second.length, point (second.getD i 0) = firstPoint (first.getD i 0)) :
    point '' (second.toFinset : Set Nat) = firstPoint '' (first.toFinset : Set Nat) := by
  ext p
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hv)
    have hget : second.getD i.val 0 = v := (List.getD_eq_get second 0 i).trans hi
    refine ⟨first.getD i.val 0, List.mem_toFinset.mpr (polygon_getD_mem first _ (by omega)), ?_⟩
    exact (hpoint i.val i.isLt).symm.trans (congrArg point hget)
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hv)
    have hget : first.getD i.val 0 = v := (List.getD_eq_get first 0 i).trans hi
    refine ⟨second.getD i.val 0,
      List.mem_toFinset.mpr (polygon_getD_mem second _ (by omega)), ?_⟩
    exact (hpoint i.val (by omega)).trans (congrArg firstPoint hget)

namespace PolygonRegion

/-- Retain the same filled polygon and the same indexed boundary edges,
while replacing the finite original vertex labels. -/
def relabel {first second : List Nat} (P : PolygonRegion first) (point : Nat → Plane)
    (hlen : second.length = first.length) (hnodup : second.Nodup)
    (hinj : Set.InjOn point (second.toFinset : Set Nat))
    (hpoint : ∀ i < second.length, point (second.getD i 0) = P.vertex (first.getD i 0)) :
    PolygonRegion second where
  region := P.region
  vertex := point
  simple_boundary := {
    length_ge_three := by simpa only [hlen] using P.cycle_length_ge_three
    cycle_nodup := hnodup
    vertex_inj := hinj
    edge_meet := by
      intro i hi j hj hij p hpi hpj
      rw [polygonEdge_eq_of_index_match hlen hpoint i hi] at hpi
      rw [polygonEdge_eq_of_index_match hlen hpoint j hj] at hpj
      rcases P.simple_boundary.edge_meet i (by omega) j (by omega) hij p hpi hpj with h | h
      · exact Or.inl (h.trans (hpoint i hi).symm)
      · have hn : (i + 1) % second.length < second.length := Nat.mod_lt _ (by omega)
        have hright : point (second.getD ((i + 1) % second.length) 0) =
            P.vertex (first.getD ((i + 1) % first.length) 0) := by
          simpa only [hlen] using hpoint ((i + 1) % second.length) hn
        exact Or.inr (h.trans hright.symm) }
  interior_connected := P.interior_connected
  closure_interior := P.closure_interior
  frontier_eq := P.frontier_eq.trans (polygonBoundary_eq_of_index_match hlen hpoint).symm
  hull_containment := by
    rw [vertex_image_eq_of_index_match hlen hpoint]
    exact P.hull_containment

/-- Replace a definitionally different description of the same region. -/
def copyRegion {cycle : List Nat} (P : PolygonRegion cycle) (region : Set Plane)
    (hregion : P.region = region) : PolygonRegion cycle where
  region := region
  vertex := P.vertex
  simple_boundary := P.simple_boundary
  interior_connected := hregion ▸ P.interior_connected
  closure_interior := hregion ▸ P.closure_interior
  frontier_eq := hregion ▸ P.frontier_eq
  hull_containment := hregion ▸ P.hull_containment

end PolygonRegion

end Ununfoldability.Vertex

end
