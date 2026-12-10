module

public import Ununfoldability.Vertex.CornerGeometry
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

noncomputable section

/-!
# Local sectors and complementary ears of actual polygon regions

These lemmas determine the filled local sector from the actual frontier
and an exterior triangular ear. The side of a corner is not an input angle
classification. Connectedness, regular closure, and the original boundary
segments determine it. Uncompiled draft.
-/

namespace Ununfoldability.Vertex

open Set Metric
open scoped BigOperators

def unitTriangle : Set Plane := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

theorem unitTriangle_closed : IsClosed unitTriangle := by
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))

theorem unitTriangle_convex : Convex ℝ unitTriangle := by
  exact ((convex_Ici (0 : ℝ)).linear_preimage (LinearMap.fst ℝ ℝ ℝ)).inter
    (((convex_Ici (0 : ℝ)).linear_preimage (LinearMap.snd ℝ ℝ ℝ)).inter
      ((convex_Iic (1 : ℝ)).linear_preimage
        (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ)))

theorem three_point_combination_mem_convexHull (a b c : Plane)
    (α β γ : ℝ) (ha : 0 ≤ α) (hb : 0 ≤ β) (hc : 0 ≤ γ)
    (hsum : α + β + γ = 1) :
    α • a + β • b + γ • c ∈ convexHull ℝ ({a, b, c} : Set Plane) := by
  have h := (convex_convexHull ℝ ({a, b, c} : Set Plane)).sum_mem
    (t := Finset.univ) (w := (![α, β, γ] : Fin 3 → ℝ))
    (z := (![a, b, c] : Fin 3 → Plane))
    (by
      intro i hi
      fin_cases i
      · exact ha
      · exact hb
      · exact hc)
    (by simpa [Fin.sum_univ_succ, add_assoc] using hsum)
    (by intro i hi; fin_cases i <;> apply subset_convexHull ℝ _ <;> simp)
  simpa [Fin.sum_univ_succ, add_assoc] using h

theorem unitTriangle_eq_convexHull :
    unitTriangle = convexHull ℝ ({((1, 0) : Plane), 0, (0, 1)} : Set Plane) := by
  apply Set.Subset.antisymm
  · intro p hp
    have h := three_point_combination_mem_convexHull ((1, 0) : Plane) 0 (0, 1)
      p.1 (1 - p.1 - p.2) p.2 hp.1 (by linarith [hp.2.2]) hp.2.1 (by ring)
    convert h using 1 <;> ext <;> simp
  · apply convexHull_min _ unitTriangle_convex
    intro p hp
    rcases hp with rfl | rfl | rfl <;> norm_num [unitTriangle]

theorem unitTriangle_eq_convexHull_origin :
    unitTriangle = convexHull ℝ ({(0 : Plane), (1, 0), (0, 1)} : Set Plane) := by
  rw [unitTriangle_eq_convexHull]
  congr 1
  ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

theorem unitTriangle_frontier_subset :
    frontier unitTriangle ⊆
      segment ℝ ((1, 0) : Plane) 0 ∪ segment ℝ (0 : Plane) (0, 1) ∪
        segment ℝ ((1, 0) : Plane) (0, 1) := by
  intro p hp
  have hpT := unitTriangle_closed.frontier_subset hp
  have hcases : p.1 = 0 ∨ p.2 = 0 ∨ p.1 + p.2 = 1 := by
    by_contra hn
    push_neg at hn
    have hx : 0 < p.1 := lt_of_le_of_ne hpT.1 hn.1.symm
    have hy : 0 < p.2 := lt_of_le_of_ne hpT.2.1 hn.2.1.symm
    have hsum : p.1 + p.2 < 1 := lt_of_le_of_ne hpT.2.2 hn.2.2
    have hopen : IsOpen {q : Plane | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1} :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
    have hsub : {q : Plane | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1} ⊆ unitTriangle :=
      fun q hq => ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩
    have hinside : p ∈ interior unitTriangle :=
      interior_maximal hsub hopen ⟨hx, hy, hsum⟩
    exact Set.disjoint_left.mp disjoint_interior_frontier hinside hp
  rcases hcases with hx | hy | hsum
  · apply Or.inl ∘ Or.inr
    refine ⟨1 - p.2, p.2, by linarith [hpT.2.2], hpT.2.1, by ring, ?_⟩
    ext <;> simp [hx]
  · apply Or.inl ∘ Or.inl
    refine ⟨p.1, 1 - p.1, hpT.1, by linarith [hpT.2.2], by ring, ?_⟩
    ext <;> simp [hy]
  · apply Or.inr
    refine ⟨p.1, p.2, hpT.1, hpT.2.1, hsum, ?_⟩
    ext <;> simp

theorem PolygonRegion.normalized_corner_frontier_nonnegative
    {cycle : List Nat} (P : PolygonRegion cycle) (v a b : Nat)
    (hcorner : CycleCorner cycle v a b)
    (hv : P.vertex v = 0) (ha : P.vertex a = (1, 0)) (hb : P.vertex b = (0, 1)) :
    ∃ r > 0, ∀ p ∈ ball (0 : Plane) r, p ∈ frontier P.region → 0 ≤ min p.1 p.2 := by
  obtain ⟨r, hr, hlocal⟩ := P.exists_ball_frontier_incident v hcorner.center_mem
  refine ⟨r, hr, ?_⟩
  intro p hp hfront
  obtain ⟨i, hi, hincident, hedge⟩ := hlocal p (by simpa only [hv] using hp) hfront
  rcases hcorner.incident_edge_endpoints P.cycle_nodup i hi hincident with
    ⟨hstart, hend⟩ | ⟨hstart, hend⟩
  · exact nonneg_min_on_segment (by norm_num) (by norm_num)
      (show p ∈ segment ℝ (0 : Plane) (0, 1) from
        by simpa only [polygonEdge, hstart, hend, hv, hb] using hedge)
  · exact nonneg_min_on_segment (by norm_num) (by norm_num)
      (show p ∈ segment ℝ ((1, 0) : Plane) 0 from
        by simpa only [polygonEdge, hstart, hend, ha, hv] using hedge)

private theorem normalized_corner_axes_frontier
    {cycle : List Nat} (P : PolygonRegion cycle) (v a b : Nat)
    (hcorner : CycleCorner cycle v a b)
    (hv : P.vertex v = 0) (ha : P.vertex a = (1, 0)) (hb : P.vertex b = (0, 1))
    (p : Plane) (hmin : min p.1 p.2 = 0) (hx : p.1 ≤ 1) (hy : p.2 ≤ 1) :
    p ∈ frontier P.region := by
  rcases le_total p.1 p.2 with hxy | hyx
  · have hx0 : p.1 = 0 := by simpa only [min_eq_left hxy] using hmin
    apply P.boundary_segment_subset_frontier v b hcorner.following_edge
    rw [hv, hb]
    refine ⟨1 - p.2, p.2, by linarith, by linarith, by ring, ?_⟩
    ext <;> simp [hx0]
  · have hy0 : p.2 = 0 := by simpa only [min_eq_right hyx] using hmin
    apply P.boundary_segment_subset_frontier a v hcorner.preceding_edge
    rw [ha, hv]
    refine ⟨p.1, 1 - p.1, by linarith, by linarith, by ring, ?_⟩
    ext <;> simp [hy0]

/-- An excluded local ear forces the filled outer sector. This replaces
an angle premise by actual region disjointness with the neighboring
triangle, and yields both backward rays. -/
theorem PolygonRegion.normalized_corner_reverse_rays_of_ear_exterior
    {cycle : List Nat} (P : PolygonRegion cycle) (v a b : Nat)
    (hcorner : CycleCorner cycle v a b)
    (hv : P.vertex v = 0) (ha : P.vertex a = (1, 0)) (hb : P.vertex b = (0, 1))
    (hear : Disjoint (interior P.region) unitTriangle) :
    ∃ ε > 0, ∀ q : ℝ, 0 < q → q < ε →
      ((-q, 0) : Plane) ∈ interior P.region ∧ ((0, -q) : Plane) ∈ interior P.region := by
  obtain ⟨r, hr, hfront⟩ := P.normalized_corner_frontier_nonnegative v a b hcorner hv ha hb
  let ε := min r (1 / 4 : ℝ)
  have hε : 0 < ε := lt_min hr (by norm_num)
  let W : Set Plane := ball (0 : Plane) ε ∩ {p | min p.1 p.2 < 0}
  have hWavoid : Disjoint W (frontier P.region) := by
    apply Set.disjoint_left.mpr
    intro p hp hpf
    have hball : p ∈ ball (0 : Plane) r :=
      ball_subset_ball (min_le_left _ _) hp.1
    exact (not_lt_of_ge (hfront p hball hpf)) hp.2
  have hzcl : (0 : Plane) ∈ closure (interior P.region) := by
    rw [P.closure_interior, ← hv]
    exact P.vertex_mem v hcorner.center_mem
  obtain ⟨p, hpball, hpinside⟩ := mem_closure_iff.mp hzcl
    (ball (0 : Plane) ε) isOpen_ball (mem_ball_self hε)
  have hpcoords : |p.1| < ε ∧ |p.2| < ε := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hpball
    simpa only [Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero] using hpball
  have hx : p.1 < 1 / 4 := lt_of_le_of_lt (le_abs_self _) hpcoords.1 |>.trans_le (min_le_right _ _)
  have hy : p.2 < 1 / 4 := lt_of_le_of_lt (le_abs_self _) hpcoords.2 |>.trans_le (min_le_right _ _)
  have hpnegative : min p.1 p.2 < 0 := by
    by_contra hn
    have hm : 0 ≤ min p.1 p.2 := le_of_not_gt hn
    have hpT : p ∈ unitTriangle := ⟨(le_min_iff.mp hm).1,
      (le_min_iff.mp hm).2, by linarith⟩
    exact Set.disjoint_left.mp hear hpinside hpT
  have hWsubset : W ⊆ interior P.region :=
    preconnected_subset_interior_of_avoids_frontier
      (outside_quadrant_ball_preconnected hε) hWavoid ⟨p, ⟨hpball, hpnegative⟩, hpinside⟩
  refine ⟨ε, hε, ?_⟩
  intro q hq hqε
  constructor
  · apply hWsubset
    refine ⟨?_, min_lt_iff.mpr (Or.inl (neg_lt_zero.mpr hq))⟩
    simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, abs_of_pos hq,
      max_eq_left hq.le] using hqε
  · apply hWsubset
    refine ⟨?_, min_lt_iff.mpr (Or.inr (neg_lt_zero.mpr hq))⟩
    simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, abs_of_pos hq,
      max_eq_right hq.le] using hqε

/-- At an exposed hull corner, the outer sector is exterior. The hull
bound only excludes the strictly negative quadrant; it does not encode a
filled-sector or corner conclusion. -/
theorem PolygonRegion.normalized_outer_sector_exterior
    {cycle : List Nat} (P : PolygonRegion cycle) (v a b : Nat)
    (hcorner : CycleCorner cycle v a b)
    (hv : P.vertex v = 0) (ha : P.vertex a = (1, 0)) (hb : P.vertex b = (0, 1))
    (hbound : ∀ p ∈ P.region, 0 ≤ p.1 ∨ 0 ≤ p.2) :
    ∃ r > 0, ball (0 : Plane) r ∩ {p | min p.1 p.2 < 0} ⊆ interior P.regionᶜ := by
  obtain ⟨r, hr, hfront⟩ := P.normalized_corner_frontier_nonnegative v a b hcorner hv ha hb
  let W : Set Plane := ball (0 : Plane) r ∩ {p | min p.1 p.2 < 0}
  have hWavoid : Disjoint W (frontier P.regionᶜ) := by
    rw [frontier_compl]
    apply Set.disjoint_left.mpr
    intro p hp hpf
    exact (not_lt_of_ge (hfront p hp.1 hpf)) hp.2
  have hsampleball : ((-r / 2, -r / 2) : Plane) ∈ ball (0 : Plane) r := by
    simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Prod.fst_zero,
      Prod.snd_zero, sub_zero, max_self]
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hsampleout : ((-r / 2, -r / 2) : Plane) ∈ interior P.regionᶜ := by
    rw [P.isClosed.isOpen_compl.interior_eq]
    intro hp
    rcases hbound _ hp with hx | hy
    · dsimp at hx
      linarith
    · dsimp at hy
      linarith
  refine ⟨r, hr, preconnected_subset_interior_of_avoids_frontier
    (outside_quadrant_ball_preconnected hr) hWavoid ?_⟩
  have hsampleNeg : -r / 2 < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hr) (by norm_num)
  exact ⟨(-r / 2, -r / 2), ⟨hsampleball, min_lt_iff.mpr (Or.inl hsampleNeg)⟩, hsampleout⟩

/-- A connected actual polygon interior avoiding a closed barrier's
frontier lies outside that barrier if one point of the polygon's regular
closure lies outside. -/
theorem PolygonRegion.interior_avoids_closed_barrier
    {cycle : List Nat} (P : PolygonRegion cycle) (barrier : Set Plane)
    (hclosed : IsClosed barrier) (hfront : Disjoint (interior P.region) (frontier barrier))
    (c : Plane) (hc : c ∈ P.region) (hcnot : c ∉ barrier) :
    Disjoint (interior P.region) barrier := by
  have hccl : c ∈ closure (interior P.region) := by rwa [P.closure_interior]
  obtain ⟨p, hpoutside, hpinside⟩ := mem_closure_iff.mp hccl barrierᶜ
    hclosed.isOpen_compl hcnot
  have hmeet : (interior P.region ∩ interior barrierᶜ).Nonempty :=
    ⟨p, hpinside, by simpa only [hclosed.isOpen_compl.interior_eq] using hpoutside⟩
  have hsub := preconnected_subset_interior_of_avoids_frontier
    P.interior_connected.isPreconnected
    (by simpa only [frontier_compl] using hfront) hmeet
  exact Set.disjoint_left.mpr (fun p hp hpb => (interior_subset (hsub hp)) hpb)

/-- A new diagonal starting in the outer sector of an exposed original
corner remains exterior whenever it avoids the actual polygon frontier. -/
theorem PolygonRegion.normalized_diagonal_exterior
    {cycle : List Nat} (P : PolygonRegion cycle) (v a b : Nat)
    (hcorner : CycleCorner cycle v a b)
    (hv : P.vertex v = 0) (ha : P.vertex a = (1, 0)) (hb : P.vertex b = (0, 1))
    (hbound : ∀ p ∈ P.region, 0 ≤ p.1 ∨ 0 ≤ p.2)
    (y : Plane) (hy : min y.1 y.2 < 0)
    (havoid : Disjoint (openSegment ℝ (0 : Plane) y) (frontier P.region)) :
    openSegment ℝ (0 : Plane) y ⊆ interior P.regionᶜ := by
  obtain ⟨r, hr, houter⟩ := P.normalized_outer_sector_exterior v a b hcorner hv ha hb hbound
  let d := 2 * (r + ‖y‖ + 1)
  have hd : 0 < d := by dsimp [d]; positivity
  let t := r / d
  have ht : 0 < t := div_pos hr hd
  have ht1 : t < 1 := by
    apply (div_lt_one hd).mpr
    dsimp [d]
    nlinarith [norm_nonneg y]
  have hnorm : t * ‖y‖ < r := by
    dsimp [t]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hd).mpr
    dsimp [d]
    nlinarith [norm_nonneg y]
  have hball : t • y ∈ ball (0 : Plane) r := by
    simpa [Metric.mem_ball, dist_eq_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht] using hnorm
  have hnegative : min (t • y).1 (t • y).2 < 0 := by
    rcases min_lt_iff.mp hy with hyx | hyy
    · exact min_lt_iff.mpr (Or.inl (mul_neg_of_pos_of_neg ht hyx))
    · exact min_lt_iff.mpr (Or.inr (mul_neg_of_pos_of_neg ht hyy))
  have hseg : t • y ∈ openSegment ℝ (0 : Plane) y := by
    exact ⟨1 - t, t, sub_pos.mpr ht1, ht, by ring, by simp⟩
  apply preconnected_subset_interior_of_avoids_frontier
    (convex_openSegment (𝕜 := ℝ) (0 : Plane) y).isPreconnected
    (by simpa only [frontier_compl] using havoid)
    ⟨t • y, hseg, houter ⟨hball, hnegative⟩⟩

/-- An exterior diagonal closes an actual triangular ear. Its two other
sides are original boundary edges; connected interior and one original
point outside the ear determine the filled local sector at the corner. -/
theorem PolygonRegion.normalized_corner_reverse_rays_of_exterior_diagonal
    {cycle : List Nat} (P : PolygonRegion cycle) (v a b : Nat)
    (hcorner : CycleCorner cycle v a b)
    (hv : P.vertex v = 0) (ha : P.vertex a = (1, 0)) (hb : P.vertex b = (0, 1))
    (hdiagonal : openSegment ℝ ((1, 0) : Plane) (0, 1) ⊆ interior P.regionᶜ)
    (c : Plane) (hc : c ∈ P.region) (hcnot : c ∉ unitTriangle) :
    ∃ ε > 0, ∀ q : ℝ, 0 < q → q < ε →
      ((-q, 0) : Plane) ∈ interior P.region ∧ ((0, -q) : Plane) ∈ interior P.region := by
  have hfront : Disjoint (interior P.region) (frontier unitTriangle) := by
    apply Set.disjoint_left.mpr
    intro p hp hpf
    rcases unitTriangle_frontier_subset hpf with (hax | hxb) | hab
    · have hpfront := P.boundary_segment_subset_frontier a v hcorner.preceding_edge
        (by simpa only [ha, hv] using hax)
      exact Set.disjoint_left.mp disjoint_interior_frontier hp hpfront
    · have hpfront := P.boundary_segment_subset_frontier v b hcorner.following_edge
        (by simpa only [hv, hb] using hxb)
      exact Set.disjoint_left.mp disjoint_interior_frontier hp hpfront
    · rw [← insert_endpoints_openSegment ℝ ((1, 0) : Plane) (0, 1)] at hab
      rcases hab with hpA | hpB | hopen
      · have hpfront : p ∈ frontier P.region := by
          rw [hpA, ← ha]
          exact P.vertex_mem_frontier a hcorner.preceding_mem
        exact Set.disjoint_left.mp disjoint_interior_frontier hp hpfront
      · have hpfront : p ∈ frontier P.region := by
          rw [hpB, ← hb]
          exact P.vertex_mem_frontier b hcorner.following_mem
        exact Set.disjoint_left.mp disjoint_interior_frontier hp hpfront
      · exact (interior_subset (hdiagonal hopen)) (interior_subset hp)
  exact P.normalized_corner_reverse_rays_of_ear_exterior v a b hcorner hv ha hb
    (P.interior_avoids_closed_barrier unitTriangle unitTriangle_closed hfront c hc hcnot)

/-- The exterior-diagonal ear criterion in the original face coordinates.
It produces actual interior backward rays and can be combined directly
with the exact common-cell intersection theorem. -/
theorem PolygonRegion.corner_reverse_rays_of_exterior_diagonal
    {cycle : List Nat} (P : PolygonRegion cycle) (v a b : Nat)
    (hcorner : CycleCorner cycle v a b)
    (harea : planarArea (P.vertex v) (P.vertex a) (P.vertex b) ≠ 0)
    (hdiagonal : openSegment ℝ (P.vertex a) (P.vertex b) ⊆ interior P.regionᶜ)
    (c : Plane) (hc : c ∈ P.region)
    (hcnot : c ∉ convexHull ℝ ({P.vertex a, P.vertex v, P.vertex b} : Set Plane)) :
    ∃ ε > 0, ∀ q : ℝ, 0 < q → q < ε →
      P.vertex v - q • (P.vertex a - P.vertex v) ∈ interior P.region ∧
        P.vertex v - q • (P.vertex b - P.vertex v) ∈ interior P.region := by
  obtain ⟨e, hev, hea, heb⟩ :=
    exists_corner_normalization (P.vertex v) (P.vertex a) (P.vertex b) harea
  let home : Plane ≃ₜ Plane := e.toContinuousAffineEquiv.toHomeomorph
  have hnewdiagonal : openSegment ℝ ((1, 0) : Plane) (0, 1) ⊆
      interior (P.affineImage e).regionᶜ := by
    intro p hp
    have himage : p ∈ e '' openSegment ℝ (P.vertex a) (P.vertex b) := by
      change p ∈ e.toAffineMap '' openSegment ℝ (P.vertex a) (P.vertex b)
      rw [image_openSegment ℝ e.toAffineMap]
      change p ∈ openSegment ℝ (e (P.vertex a)) (e (P.vertex b))
      rw [hea, heb]
      exact hp
    obtain ⟨q, hq, rfl⟩ := himage
    change home q ∈ interior (home '' P.region)ᶜ
    rw [← home.image_compl, ← home.image_interior]
    exact ⟨q, hdiagonal hq, rfl⟩
  have hcimage : e c ∈ (P.affineImage e).region := ⟨c, hc, rfl⟩
  have hcexterior : e c ∉ unitTriangle := by
    rw [unitTriangle_eq_convexHull, ← hea, ← hev, ← heb]
    have heareq : e '' convexHull ℝ
        ({P.vertex a, P.vertex v, P.vertex b} : Set Plane) =
        convexHull ℝ ({e (P.vertex a), e (P.vertex v), e (P.vertex b)} : Set Plane) := by
      change e.toAffineMap '' convexHull ℝ ({P.vertex a, P.vertex v, P.vertex b} : Set Plane) = _
      rw [e.toAffineMap.image_convexHull, Set.image_insert_eq, Set.image_insert_eq,
        Set.image_singleton]
      rfl
    rw [← heareq]
    rintro ⟨q, hq, heq⟩
    exact hcnot (by simpa only [e.injective heq] using hq)
  obtain ⟨ε, hε, hnew⟩ := (P.affineImage e).normalized_corner_reverse_rays_of_exterior_diagonal
    v a b hcorner hev hea heb hnewdiagonal (e c) hcimage hcexterior
  have pullback {x : Plane} (hx : e x ∈ interior (P.affineImage e).region) :
      x ∈ interior P.region := by
    change home x ∈ interior (home '' P.region) at hx
    rw [← home.image_interior] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    simpa only [home.injective hyx] using hy
  have hray (u : Nat) (q : ℝ) :
      e (P.vertex v - q • (P.vertex u - P.vertex v)) =
        AffineMap.lineMap (e (P.vertex v)) (e (P.vertex u)) (-q) := by
    rw [← e.apply_lineMap]
    congr 1
    ext <;> simp [AffineMap.lineMap_apply_module] <;> ring
  refine ⟨ε, hε, ?_⟩
  intro q hq hqε
  obtain ⟨hqa, hqb⟩ := hnew q hq hqε
  constructor
  · apply pullback
    rw [hray, hev, hea]
    simpa [AffineMap.lineMap_apply_module] using hqa
  · apply pullback
    rw [hray, hev, heb]
    simpa [AffineMap.lineMap_apply_module] using hqb

end Ununfoldability.Vertex

end
