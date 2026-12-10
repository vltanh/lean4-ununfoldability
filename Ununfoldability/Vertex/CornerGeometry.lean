module

public import Ununfoldability.Vertex.PolygonRegion
public import Ununfoldability.Vertex.Minima.TriangleBarycentric
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

@[expose] public section

noncomputable section

/-!
# Actual polygon regions at a triangular-hull corner

The reverse-edge ray is derived from connectedness and the actual frontier,
not assumed as a corner-soundness premise. In affine coordinates with the
omitted vertex at the origin and its two neighbors on the positive axes,
the small first-quadrant notch is separated from the connected face interior
by the two original edges. A hull vertex on the other side determines which
component is the filled polygon. Locally, the other sector is connected and
has no frontier points, so both negative axis rays belong to the face.

The normalized theorem is a genuine region theorem. Transporting an
arbitrary nonflat triangular-hull corner into these affine coordinates and
handling flat corners are separate geometric steps. Source draft only.
-/

namespace Ununfoldability.Vertex

open Set Metric

/-- A connected set avoiding a region's actual frontier lies on one side.
An interior point determines that side. -/
theorem preconnected_subset_interior_of_avoids_frontier
    {s region : Set Plane} (hs : IsPreconnected s)
    (havoid : Disjoint s (frontier region))
    (hmeet : (s ∩ interior region).Nonempty) : s ⊆ interior region := by
  refine IsPreconnected.subset_left_of_subset_union (v := interior regionᶜ)
    isOpen_interior isOpen_interior ?_ ?_ hmeet hs
  · apply Set.disjoint_left.mpr
    intro p hp hpc
    have hnot : p ∈ regionᶜ := interior_subset hpc
    exact hnot (interior_subset hp)
  · rw [← compl_frontier_eq_union_interior]
    intro p hp
    exact fun hf => (Set.disjoint_left.mp havoid) hp hf

private theorem isClosed_polygonEdge (cycle : List Nat) (point : Nat → Plane) (i : Nat) :
    IsClosed (polygonEdge cycle point i) := by
  unfold polygonEdge
  rw [← convexHull_pair]
  exact (((Set.finite_singleton _).insert _).isCompact_convexHull ℝ).isClosed

/-- Nonincident edges have positive distance from an original vertex.
Consequently a sufficiently small neighborhood of that vertex contains
only the two original incident boundary edges. -/
theorem PolygonRegion.exists_ball_frontier_incident
    {cycle : List Nat} (P : PolygonRegion cycle) (v : Nat) (hv : v ∈ cycle) :
    ∃ r > 0, ∀ p ∈ ball (P.vertex v) r, p ∈ frontier P.region →
      ∃ i < cycle.length,
        (cycle.getD i 0 = v ∨ cycle.getD ((i + 1) % cycle.length) 0 = v) ∧
        p ∈ polygonEdge cycle P.vertex i := by
  classical
  let remote := (Finset.range cycle.length).filter fun i =>
    cycle.getD i 0 ≠ v ∧ cycle.getD ((i + 1) % cycle.length) 0 ≠ v
  let far : Set Plane := ⋃ i ∈ remote, polygonEdge cycle P.vertex i
  have hclosed : IsClosed far :=
    isClosed_biUnion_finset (fun i _ => isClosed_polygonEdge cycle P.vertex i)
  have hvfar : P.vertex v ∉ far := by
    intro hmem
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
    obtain ⟨himem, hvi⟩ := Set.mem_iUnion.mp hi
    have hi' := Finset.mem_filter.mp himem
    exact P.simple_boundary.vertex_not_mem_edge v i hv
      (Finset.mem_range.mp hi'.1) hi'.2.1.symm hi'.2.2.symm hvi
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl (P.vertex v) hvfar
  refine ⟨r, hr, ?_⟩
  intro p hp hfront
  rw [P.frontier_eq] at hfront
  obtain ⟨i, hi, hedge⟩ := hfront
  by_cases hleft : cycle.getD i 0 = v
  · exact ⟨i, hi, Or.inl hleft, hedge⟩
  by_cases hright : cycle.getD ((i + 1) % cycle.length) 0 = v
  · exact ⟨i, hi, Or.inr hright, hedge⟩
  have himem : i ∈ remote :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hleft, hright⟩
  exact False.elim ((hball hp) (Set.mem_iUnion.mpr
    ⟨i, Set.mem_iUnion.mpr ⟨himem, hedge⟩⟩))

theorem nonneg_min_on_segment {a b p : Plane}
    (ha : 0 ≤ a.1 ∧ 0 ≤ a.2) (hb : 0 ≤ b.1 ∧ 0 ≤ b.2)
    (hp : p ∈ segment ℝ a b) : 0 ≤ min p.1 p.2 := by
  obtain ⟨u, w, hu, hw, _, rfl⟩ := hp
  dsimp
  exact le_min
    (add_nonneg (mul_nonneg hu ha.1) (mul_nonneg hw hb.1))
    (add_nonneg (mul_nonneg hu ha.2) (mul_nonneg hw hb.2))

theorem outside_quadrant_ball_preconnected {r : ℝ} (hr : 0 < r) :
    IsPreconnected (ball (0 : Plane) r ∩ {p | min p.1 p.2 < 0}) := by
  have hcx : Convex ℝ {p : Plane | p.1 < 0} :=
    (convex_Iio (0 : ℝ)).linear_preimage (LinearMap.fst ℝ ℝ ℝ)
  have hcy : Convex ℝ {p : Plane | p.2 < 0} :=
    (convex_Iio (0 : ℝ)).linear_preimage (LinearMap.snd ℝ ℝ ℝ)
  have hx := ((convex_ball (0 : Plane) r).inter hcx).isPreconnected
  have hy := ((convex_ball (0 : Plane) r).inter hcy).isPreconnected
  have hball : ((-r / 2, -r / 2) : Plane) ∈ ball (0 : Plane) r := by
    simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Prod.fst_zero,
      Prod.snd_zero, sub_zero, max_self]
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hmeet : ((ball (0 : Plane) r ∩ {p | p.1 < 0}) ∩
      (ball (0 : Plane) r ∩ {p | p.2 < 0})).Nonempty :=
    ⟨(-r / 2, -r / 2), ⟨hball, by dsimp; linarith⟩,
      ⟨hball, by dsimp; linarith⟩⟩
  have hu := IsPreconnected.union' hmeet hx hy
  have heq : (ball (0 : Plane) r ∩ {p | p.1 < 0}) ∪
      (ball (0 : Plane) r ∩ {p | p.2 < 0}) =
      ball (0 : Plane) r ∩ {p | min p.1 p.2 < 0} := by
    ext p
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq, min_lt_iff]
    tauto
  simpa only [heq] using hu

/-- At an actual nonflat triangular-hull corner, normalized by its two
incident edge directions, the filled face contains both backward rays.
The only region assumptions are those of `PolygonRegion`; the listed
triangle containment and original cyclic neighbors are explicit geometry.
This derives the reflex behavior, including positive neighborhoods along
the rays, without an assumed angle classification. -/
theorem PolygonRegion.normalized_triangle_corner_reverse_rays
    {cycle : List Nat} (P : PolygonRegion cycle) (v a b c : Nat)
    (hcorner : CycleCorner cycle v a b) (hc : c ∈ cycle)
    (hv : P.vertex v = 0) (ha : P.vertex a = (1, 0))
    (hb : P.vertex b = (0, 1))
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < s ∨ 0 < t)
    (hcpos : P.vertex c = (-s, -t))
    (hhull : P.region ⊆ convexHull ℝ
      ({P.vertex a, P.vertex b, P.vertex c} : Set Plane)) :
    ∃ ε > 0, ∀ q : ℝ, 0 < q → q < ε →
      ((-q, 0) : Plane) ∈ interior P.region ∧
        ((0, -q) : Plane) ∈ interior P.region := by
  have hconv : Convex ℝ {p : Plane | p.1 + p.2 ≤ 1} :=
    (convex_Iic (1 : ℝ)).linear_preimage
      (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ)
  have hcap : ∀ p ∈ P.region, p.1 + p.2 ≤ 1 := by
    intro p hp
    apply convexHull_min (s := ({P.vertex a, P.vertex b, P.vertex c} : Set Plane))
      ?_ hconv (hhull hp)
    intro x hx
    rcases hx with rfl | rfl | rfl
    · simp [ha]
    · simp [hb]
    · simp only [hcpos]
      dsimp
      linarith
  have hzero : ∀ p ∈ interior P.region, min p.1 p.2 ≠ 0 := by
    intro p hp heq
    have hpbound := hcap p (interior_subset hp)
    rcases le_total p.1 p.2 with hxy | hyx
    · have hx0 : p.1 = 0 := by simpa only [min_eq_left hxy] using heq
      have hy0 : 0 ≤ p.2 := by linarith
      have hy1 : p.2 ≤ 1 := by linarith
      have hseg : p ∈ segment ℝ (0 : Plane) (0, 1) := by
        refine ⟨1 - p.2, p.2, by linarith, hy0, by ring, ?_⟩
        ext <;> simp [hx0]
      have hfront : p ∈ frontier P.region :=
        P.boundary_segment_subset_frontier v b hcorner.following_edge
          (by simpa only [hv, hb] using hseg)
      exact Set.disjoint_left.mp disjoint_interior_frontier hp hfront
    · have hy0 : p.2 = 0 := by simpa only [min_eq_right hyx] using heq
      have hx0 : 0 ≤ p.1 := by linarith
      have hx1 : p.1 ≤ 1 := by linarith
      have hseg : p ∈ segment ℝ (0 : Plane) (1, 0) := by
        refine ⟨1 - p.1, p.1, by linarith, hx0, by ring, ?_⟩
        ext <;> simp [hy0]
      have hfront : p ∈ frontier P.region :=
        P.boundary_segment_subset_frontier a v hcorner.preceding_edge
          (by simpa only [hv, ha, segment_symm ℝ (1, 0) (0 : Plane)] using hseg)
      exact Set.disjoint_left.mp disjoint_interior_frontier hp hfront
  have houtside : ∀ p ∈ interior P.region, min p.1 p.2 < 0 := by
    rcases P.interior_connected.isPreconnected.mapsTo_Ioi_or_Iio
      (continuous_fst.min continuous_snd).continuousOn hzero with hpos | hneg
    · have hsub : interior P.region ⊆ {p : Plane | 0 ≤ min p.1 p.2} :=
        fun p hp => (hpos hp).le
      have hclosed : IsClosed {p : Plane | 0 ≤ min p.1 p.2} :=
        isClosed_le continuous_const (continuous_fst.min continuous_snd)
      have hc' : P.vertex c ∈ closure (interior P.region) := by
        rw [P.closure_interior]
        exact P.vertex_mem c hc
      have hcnonneg := closure_minimal hsub hclosed hc'
      have hcneg : min (P.vertex c).1 (P.vertex c).2 < 0 := by
        rw [hcpos]
        exact min_lt_iff.mpr (hst.imp (neg_lt_zero.mpr) (neg_lt_zero.mpr))
      exact False.elim ((not_lt_of_ge hcnonneg) hcneg)
    · exact hneg
  obtain ⟨ε, hε, hlocal⟩ := P.exists_ball_frontier_incident v hcorner.center_mem
  have hlocal' : ∀ p ∈ ball (0 : Plane) ε, p ∈ frontier P.region →
      0 ≤ min p.1 p.2 := by
    intro p hp hfront
    obtain ⟨i, hi, hincident, hedge⟩ := hlocal p (by simpa only [hv] using hp) hfront
    rcases hcorner.incident_edge_endpoints P.cycle_nodup i hi hincident with
      ⟨hstart, hend⟩ | ⟨hstart, hend⟩
    · have hseg : p ∈ segment ℝ (0 : Plane) (0, 1) := by
        simpa only [polygonEdge, hstart, hend, hv, hb] using hedge
      exact nonneg_min_on_segment (by norm_num) (by norm_num) hseg
    · have hseg : p ∈ segment ℝ ((1, 0) : Plane) 0 := by
        simpa only [polygonEdge, hstart, hend, ha, hv] using hedge
      exact nonneg_min_on_segment (by norm_num) (by norm_num) hseg
  let W : Set Plane := ball (0 : Plane) ε ∩ {p | min p.1 p.2 < 0}
  have hWavoid : Disjoint W (frontier P.region) := by
    apply Set.disjoint_left.mpr
    intro p hp hfront
    exact (not_lt_of_ge (hlocal' p hp.1 hfront)) hp.2
  have hzcl : (0 : Plane) ∈ closure (interior P.region) := by
    rw [P.closure_interior, ← hv]
    exact P.vertex_mem v hcorner.center_mem
  obtain ⟨p, hpball, hpU⟩ := mem_closure_iff.mp hzcl
    (ball (0 : Plane) ε) isOpen_ball (mem_ball_self hε)
  have hWmeet : (W ∩ interior P.region).Nonempty :=
    ⟨p, ⟨hpball, houtside p hpU⟩, hpU⟩
  have hWsubset : W ⊆ interior P.region :=
    preconnected_subset_interior_of_avoids_frontier
      (outside_quadrant_ball_preconnected hε) hWavoid hWmeet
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

/-- Every noncollinear pair of edge directions gives actual invertible
affine coordinates sending the corner to zero and the neighbors to the
two positive unit vectors. The inverse matrix is exhibited explicitly. -/
theorem exists_corner_normalization (v a b : Plane)
    (harea : planarArea v a b ≠ 0) :
    ∃ e : Plane ≃ᵃ[ℝ] Plane, e v = 0 ∧ e a = (1, 0) ∧ e b = (0, 1) := by
  let u := a - v
  let w := b - v
  let det := u.1 * w.2 - u.2 * w.1
  have hdet : det ≠ 0 := harea
  let L : Plane →ₗ[ℝ] Plane := {
    toFun := fun p => p.1 • u + p.2 • w
    map_add' := by intro p q; ext <;> dsimp <;> ring
    map_smul' := by intro r p; ext <;> dsimp <;> ring }
  let inv : Plane → Plane := fun p =>
    ((w.2 * p.1 - w.1 * p.2) / det,
      (-u.2 * p.1 + u.1 * p.2) / det)
  have hleft (p : Plane) : inv (L p) = p := by
    apply Prod.ext <;> dsimp [inv, L] <;> field_simp [hdet] <;> unfold det <;> ring
  have hright (p : Plane) : L (inv p) = p := by
    apply Prod.ext <;> dsimp [inv, L] <;> field_simp [hdet] <;> unfold det <;> ring
  have hbij : Function.Bijective L := by
    constructor
    · intro p q hpq
      exact (hleft p).symm.trans ((congrArg inv hpq).trans (hleft q))
    · intro p
      exact ⟨inv p, hright p⟩
  let lin := LinearEquiv.ofBijective L hbij
  let e := AffineEquiv.ofLinearEquiv lin.symm v (0 : Plane)
  refine ⟨e, ?_, ?_, ?_⟩
  · change lin.symm (v - v) + 0 = 0
    simp
  · change lin.symm (a - v) + 0 = (1, 0)
    rw [add_zero]
    apply lin.injective
    rw [lin.apply_symm_apply]
    change a - v = L (1, 0)
    simp [L, u]
  · change lin.symm (b - v) + 0 = (0, 1)
    rw [add_zero]
    apply lin.injective
    rw [lin.apply_symm_apply]
    change b - v = L (0, 1)
    simp [L, w]

/-- The normalized reverse-ray theorem transported to the original actual
face, for a positive coefficient at the opposite hull vertex. No strictness
at the two neighboring hull vertices is assumed. -/
theorem PolygonRegion.triangle_corner_reverse_rays_of_positive_opposite
    {cycle : List Nat} (P : PolygonRegion cycle) (v a b c : Nat)
    (hcorner : CycleCorner cycle v a b) (hc : c ∈ cycle)
    (hvc : P.vertex v ≠ P.vertex c)
    (harea : planarArea (P.vertex a) (P.vertex b) (P.vertex c) ≠ 0)
    (hhull : P.region ⊆ convexHull ℝ
      ({P.vertex a, P.vertex b, P.vertex c} : Set Plane))
    (α β γ : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hsum : α + β + γ = 1)
    (hpoint : P.vertex v = α • P.vertex a + β • P.vertex b + γ • P.vertex c) :
    ∃ ε > 0, ∀ q : ℝ, 0 < q → q < ε →
      P.vertex v - q • (P.vertex a - P.vertex v) ∈ interior P.region ∧
        P.vertex v - q • (P.vertex b - P.vertex v) ∈ interior P.region := by
  have hβeq : β = 1 - α - γ := by linarith
  have hdet : planarArea (P.vertex v) (P.vertex a) (P.vertex b) =
      γ * planarArea (P.vertex a) (P.vertex b) (P.vertex c) := by
    rw [hpoint, hβeq]
    unfold planarArea
    dsimp
    ring
  have hnonflat : planarArea (P.vertex v) (P.vertex a) (P.vertex b) ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (ne_of_gt hγ) harea
  have hsome : 0 < α ∨ 0 < β := by
    by_contra hn
    push_neg at hn
    have hα0 : α = 0 := le_antisymm hn.1 hα
    have hβ0 : β = 0 := le_antisymm hn.2 hβ
    have hγ1 : γ = 1 := by linarith
    apply hvc
    simpa only [hα0, hβ0, hγ1, zero_smul, zero_add, one_smul] using hpoint
  obtain ⟨e, hev, hea, heb⟩ :=
    exists_corner_normalization (P.vertex v) (P.vertex a) (P.vertex b) hnonflat
  have heq : (0 : Plane) = α • ((1, 0) : Plane) + β • ((0, 1) : Plane) +
      γ • e (P.vertex c) := by
    have hcomb := Minima.affine_map_of_three_point_combination e.toAffineMap hsum hpoint
    change e (P.vertex v) = α • e (P.vertex a) + β • e (P.vertex b) + γ • e (P.vertex c) at hcomb
    simpa only [hev, hea, heb] using hcomb
  have hec : e (P.vertex c) = (-(α / γ), -(β / γ)) := by
    ext
    · have hx := congrArg Prod.fst heq
      dsimp at hx ⊢
      rw [← neg_div]
      apply (eq_div_iff (ne_of_gt hγ)).mpr
      nlinarith
    · have hy := congrArg Prod.snd heq
      dsimp at hy ⊢
      rw [← neg_div]
      apply (eq_div_iff (ne_of_gt hγ)).mpr
      nlinarith
  have hnewhull : (P.affineImage e).region ⊆ convexHull ℝ
      ({(P.affineImage e).vertex a, (P.affineImage e).vertex b,
        (P.affineImage e).vertex c} : Set Plane) := by
    have himage := Set.image_mono (f := e.toAffineMap) hhull
    rw [e.toAffineMap.image_convexHull, Set.image_insert_eq, Set.image_insert_eq,
      Set.image_singleton] at himage
    exact himage
  obtain ⟨ε, hε, hnew⟩ := (P.affineImage e).normalized_triangle_corner_reverse_rays
    v a b c hcorner hc hev hea heb (α / γ) (β / γ)
    (div_nonneg hα hγ.le) (div_nonneg hβ hγ.le)
    (hsome.imp (fun h => div_pos h hγ) (fun h => div_pos h hγ)) hec hnewhull
  let home : Plane ≃ₜ Plane := e.toContinuousAffineEquiv.toHomeomorph
  have pullback {x : Plane} (hx : e x ∈ interior (P.affineImage e).region) :
      x ∈ interior P.region := by
    change home x ∈ interior (home '' P.region) at hx
    rw [← home.image_interior] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have hyx' : y = x := home.injective hyx
    simpa only [hyx'] using hy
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

/-- A straight original corner supplies both reverse rays on its other
original boundary edge. This handles the zero-opposite-coefficient case
directly, without taking a limit of nonflat corners. -/
theorem PolygonRegion.flat_corner_reverse_rays
    {cycle : List Nat} (P : PolygonRegion cycle) (v a b : Nat)
    (hcorner : CycleCorner cycle v a b)
    (weight : ℝ) (hweight0 : 0 < weight) (hweight1 : weight < 1)
    (hpoint : P.vertex v = (1 - weight) • P.vertex a + weight • P.vertex b) :
    ∃ ε > 0, ∀ q : ℝ, 0 < q → q < ε →
      P.vertex v - q • (P.vertex a - P.vertex v) ∈ P.region ∧
        P.vertex v - q • (P.vertex b - P.vertex v) ∈ P.region := by
  refine ⟨min weight (1 - weight), lt_min hweight0 (sub_pos.mpr hweight1), ?_⟩
  intro q hq hqbound
  have hql : q < weight := lt_of_lt_of_le hqbound (min_le_left _ _)
  have hqr : q < 1 - weight := lt_of_lt_of_le hqbound (min_le_right _ _)
  have hlne : weight ≠ 0 := ne_of_gt hweight0
  have hrne : 1 - weight ≠ 0 := ne_of_gt (sub_pos.mpr hweight1)
  have hleft0 : 0 ≤ q * weight / (1 - weight) :=
    (div_pos (mul_pos hq hweight0) (sub_pos.mpr hweight1)).le
  have hleft1 : q * weight / (1 - weight) < 1 := by
    apply (div_lt_one (sub_pos.mpr hweight1)).mpr
    nlinarith [mul_pos hq (sub_pos.mpr hweight1)]
  have hright0 : 0 ≤ q * (1 - weight) / weight :=
    (div_pos (mul_pos hq (sub_pos.mpr hweight1)) hweight0).le
  have hright1 : q * (1 - weight) / weight < 1 := by
    apply (div_lt_one hweight0).mpr
    nlinarith [mul_pos hq hweight0]
  have hsegleft : P.vertex v - q • (P.vertex a - P.vertex v) ∈
      segment ℝ (P.vertex v) (P.vertex b) := by
    refine ⟨1 - q * weight / (1 - weight), q * weight / (1 - weight),
      by linarith, hleft0, by ring, ?_⟩
    rw [hpoint]
    ext <;> dsimp <;> field_simp [hrne] <;> ring
  have hsegright : P.vertex v - q • (P.vertex b - P.vertex v) ∈
      segment ℝ (P.vertex a) (P.vertex v) := by
    refine ⟨q * (1 - weight) / weight, 1 - q * (1 - weight) / weight,
      hright0, by linarith, by ring, ?_⟩
    rw [hpoint]
    ext <;> dsimp <;> field_simp [hlne] <;> ring
  exact ⟨P.isClosed.frontier_subset
    (P.boundary_segment_subset_frontier v b hcorner.following_edge hsegleft),
    P.isClosed.frontier_subset
      (P.boundary_segment_subset_frontier a v hcorner.preceding_edge hsegright)⟩

/-- Full actual triangular-hull corner theorem, including flat corners.
The barycentric coefficients and the affine normalization are constructed
from the original hull containment. An omitted vertex with both neighbors
among the three hull vertices contains both backward edge rays locally. -/
theorem PolygonRegion.triangle_hull_corner_reverse_rays
    {cycle : List Nat} (P : PolygonRegion cycle) (v a b c : Nat)
    (hcorner : CycleCorner cycle v a b) (hc : c ∈ cycle)
    (hva : P.vertex v ≠ P.vertex a) (hvb : P.vertex v ≠ P.vertex b)
    (hvc : P.vertex v ≠ P.vertex c)
    (harea : planarArea (P.vertex a) (P.vertex b) (P.vertex c) ≠ 0)
    (hhull : P.region ⊆ convexHull ℝ
      ({P.vertex a, P.vertex b, P.vertex c} : Set Plane)) :
    ∃ ε > 0, ∀ q : ℝ, 0 < q → q < ε →
      P.vertex v - q • (P.vertex a - P.vertex v) ∈ P.region ∧
        P.vertex v - q • (P.vertex b - P.vertex v) ∈ P.region := by
  have hab : P.vertex a ≠ P.vertex b := by
    intro heq
    apply harea
    simp [heq, planarArea]
  have hac : P.vertex a ≠ P.vertex c := by
    intro heq
    apply harea
    simp [heq, planarArea]
  have hbc : P.vertex b ≠ P.vertex c := by
    intro heq
    apply harea
    rw [heq]
    unfold planarArea
    ring
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hpoint⟩ :=
    Minima.exists_triangle_coefficients hab hac hbc
      (hhull (P.vertex_mem v hcorner.center_mem))
  by_cases hγ0 : γ = 0
  · have hsum' : α + β = 1 := by simpa only [hγ0, add_zero] using hsum
    have hpoint' : P.vertex v = α • P.vertex a + β • P.vertex b := by
      simpa only [hγ0, zero_smul, add_zero] using hpoint
    have hαpos : 0 < α := by
      by_contra hn
      have hα0 : α = 0 := le_antisymm (le_of_not_gt hn) hα
      have hβ1 : β = 1 := by linarith
      exact hvb (by simpa only [hα0, hβ1, zero_smul, zero_add, one_smul] using hpoint')
    have hβpos : 0 < β := by
      by_contra hn
      have hβ0 : β = 0 := le_antisymm (le_of_not_gt hn) hβ
      have hα1 : α = 1 := by linarith
      exact hva (by simpa only [hα1, hβ0, one_smul, zero_smul, add_zero] using hpoint')
    have hαeq : α = 1 - β := by linarith
    exact P.flat_corner_reverse_rays v a b hcorner β hβpos (by linarith)
      (by simpa only [hαeq] using hpoint')
  · have hγpos : 0 < γ := lt_of_le_of_ne hγ (Ne.symm hγ0)
    obtain ⟨ε, hε, hray⟩ := P.triangle_corner_reverse_rays_of_positive_opposite
      v a b c hcorner hc hvc harea hhull α β γ hα hβ hγpos hsum hpoint
    exact ⟨ε, hε, fun q hq hqε =>
      ⟨interior_subset (hray q hq hqε).1, interior_subset (hray q hq hqε).2⟩⟩

theorem reverse_point_eq_lineMap (v w : Plane) (q : ℝ) :
    v - q • (w - v) = AffineMap.lineMap v w (-q) := by
  ext <;> simp [AffineMap.lineMap_apply_module] <;> ring

/-- The reverse ray is available for either actual original edge at the
triangular-hull corner. This is the form needed at a shared surface edge. -/
theorem PolygonRegion.triangle_hull_corner_incident_reverse_ray
    {cycle : List Nat} (P : PolygonRegion cycle) (v a b c w : Nat)
    (hcorner : CycleCorner cycle v a b) (hc : c ∈ cycle)
    (hva : P.vertex v ≠ P.vertex a) (hvb : P.vertex v ≠ P.vertex b)
    (hvc : P.vertex v ≠ P.vertex c)
    (harea : planarArea (P.vertex a) (P.vertex b) (P.vertex c) ≠ 0)
    (hhull : P.region ⊆ convexHull ℝ
      ({P.vertex a, P.vertex b, P.vertex c} : Set Plane))
    (hwv : w ≠ v) (hedge : Minima.boundaryEdge cycle v w = true) :
    ∃ ε > 0, ∀ q : ℝ, 0 < q → q < ε →
      AffineMap.lineMap (P.vertex v) (P.vertex w) (-q) ∈ P.region := by
  obtain ⟨ε, hε, hray⟩ := P.triangle_hull_corner_reverse_rays
    v a b c hcorner hc hva hvb hvc harea hhull
  refine ⟨ε, hε, ?_⟩
  intro q hq hqε
  rcases hcorner.boundary_neighbor P.cycle_nodup hwv hedge with rfl | rfl
  · simpa only [reverse_point_eq_lineMap] using (hray q hq hqε).1
  · simpa only [reverse_point_eq_lineMap] using (hray q hq hqε).2

/-- Actual geometric data at a triangular-hull corner. This packages only
the original neighbors, the three hull generators, and their containment;
reverse-ray membership and incompatibility are theorems, not fields. -/
structure TriangularHullCorner {cycle : List Nat} (P : PolygonRegion cycle) (v : Nat) where
  before : Nat
  after : Nat
  third : Nat
  neighbors : CycleCorner cycle v before after
  third_mem : third ∈ cycle
  omitted : v ≠ before ∧ v ≠ after ∧ v ≠ third
  noncollinear : planarArea (P.vertex before) (P.vertex after) (P.vertex third) ≠ 0
  hull_containment : P.region ⊆ convexHull ℝ
    ({P.vertex before, P.vertex after, P.vertex third} : Set Plane)

theorem TriangularHullCorner.reverse_ray {cycle : List Nat}
    {P : PolygonRegion cycle} {v : Nat} (h : TriangularHullCorner P v)
    (w : Nat) (hwv : w ≠ v) (hedge : Minima.boundaryEdge cycle v w = true) :
    ∃ ε > 0, ∀ q : ℝ, 0 < q → q < ε →
      AffineMap.lineMap (P.vertex v) (P.vertex w) (-q) ∈ P.region := by
  have hne (u : Nat) (hu : u ∈ cycle) (hvu : v ≠ u) : P.vertex v ≠ P.vertex u := by
    intro heq
    exact hvu (P.vertex_inj (List.mem_toFinset.mpr h.neighbors.center_mem)
      (List.mem_toFinset.mpr hu) heq)
  exact P.triangle_hull_corner_incident_reverse_ray v h.before h.after h.third w
    h.neighbors h.third_mem
    (hne _ h.neighbors.preceding_mem h.omitted.1)
    (hne _ h.neighbors.following_mem h.omitted.2.1)
    (hne _ h.third_mem h.omitted.2.2) h.noncollinear h.hull_containment hwv hedge

/-- Two filled faces meeting only in a common closed edge cannot both
contain a short extension beyond the same endpoint of that edge. -/
theorem shared_edge_reverse_rays_impossible
    {first second : List Nat} (P : PolygonRegion first) (Q : PolygonRegion second)
    (v w : Nat)
    (hP : ∃ ε > 0, ∀ q : ℝ, 0 < q → q < ε →
      AffineMap.lineMap (P.vertex v) (P.vertex w) (-q) ∈ P.region)
    (hQ : ∃ ε > 0, ∀ q : ℝ, 0 < q → q < ε →
      AffineMap.lineMap (Q.vertex v) (Q.vertex w) (-q) ∈ Q.region)
    (chartP chartQ : Plane →ᵃ[ℝ] Minima.Space)
    (pointV pointW : Minima.Space) (hne : pointV ≠ pointW)
    (hPv : chartP (P.vertex v) = pointV) (hPw : chartP (P.vertex w) = pointW)
    (hQv : chartQ (Q.vertex v) = pointV) (hQw : chartQ (Q.vertex w) = pointW)
    (hmeet : chartP '' P.region ∩ chartQ '' Q.region ⊆ segment ℝ pointV pointW) :
    False := by
  obtain ⟨εP, hεP, hrayP⟩ := hP
  obtain ⟨εQ, hεQ, hrayQ⟩ := hQ
  let q := min εP εQ / 2
  have hq : 0 < q := div_pos (lt_min hεP hεQ) (by norm_num)
  have hqP : q < εP := by
    have hm := min_le_left εP εQ
    dsimp [q]
    linarith [lt_min hεP hεQ]
  have hqQ : q < εQ := by
    have hm := min_le_right εP εQ
    dsimp [q]
    linarith [lt_min hεP hεQ]
  let x := AffineMap.lineMap pointV pointW (-q)
  have hxP : x ∈ chartP '' P.region := by
    refine ⟨AffineMap.lineMap (P.vertex v) (P.vertex w) (-q), hrayP q hq hqP, ?_⟩
    rw [chartP.apply_lineMap, hPv, hPw]
  have hxQ : x ∈ chartQ '' Q.region := by
    refine ⟨AffineMap.lineMap (Q.vertex v) (Q.vertex w) (-q), hrayQ q hq hqQ, ?_⟩
    rw [chartQ.apply_lineMap, hQv, hQw]
  have hx := hmeet ⟨hxP, hxQ⟩
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, ht, htx⟩ := hx
  have htq : t = -q := AffineMap.lineMap_injective ℝ hne htx
  have ht0 := ht.1
  rw [htq] at ht0
  linarith

/-- Two actual faces meeting only in their prescribed common edge cannot
both have an omitted triangular-hull corner at the same endpoint. The proof
covers flat and nonflat corners uniformly. -/
theorem shared_edge_triangle_hull_corners_impossible
    {first second : List Nat} (P : PolygonRegion first) (Q : PolygonRegion second)
    (v w : Nat) (hwv : w ≠ v)
    (hP : TriangularHullCorner P v) (hQ : TriangularHullCorner Q v)
    (hedgeP : Minima.boundaryEdge first v w = true)
    (hedgeQ : Minima.boundaryEdge second v w = true)
    (chartP chartQ : Plane →ᵃ[ℝ] Minima.Space)
    (pointV pointW : Minima.Space) (hne : pointV ≠ pointW)
    (hPv : chartP (P.vertex v) = pointV) (hPw : chartP (P.vertex w) = pointW)
    (hQv : chartQ (Q.vertex v) = pointV) (hQw : chartQ (Q.vertex w) = pointW)
    (hmeet : chartP '' P.region ∩ chartQ '' Q.region ⊆ segment ℝ pointV pointW) :
    False :=
  shared_edge_reverse_rays_impossible P Q v w
    (hP.reverse_ray w hwv hedgeP) (hQ.reverse_ray w hwv hedgeQ)
    chartP chartQ pointV pointW hne hPv hPw hQv hQw hmeet

end Ununfoldability.Vertex

end
