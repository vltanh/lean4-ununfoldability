module

public import Ununfoldability.Vertex.PolygonSectors

@[expose] public section

noncomputable section

/-!
# Complementary notches in a triangular-hull pentagon

The original boundary chain is `a-x-y-b-c-a`, with actual hull triangle
`a-b-c`. A turn toward the complementary notch at `x` produces an exterior
diagonal `a-y`, hence an exterior triangular ear and actual backward rays
at the original face corner. The proofs use the filled polygon region and
its exact frontier, not an assumed angle or reverse-ray condition.

Uncompiled draft.
-/

namespace Ununfoldability.Vertex

open Set

/-- Two noncollinear segments sharing one endpoint have no common point
on the open first segment. -/
theorem openSegment_disjoint_segment_of_noncollinear (a b c : Plane)
    (harea : planarArea a b c ≠ 0) :
    Disjoint (openSegment ℝ a b) (segment ℝ a c) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  obtain ⟨s, t, hs, ht, hst, hpEq⟩ := hp
  obtain ⟨u, v, hu, hv, huv, hqEq⟩ := hq
  have hs' : s = 1 - t := by linarith
  have hu' : u = 1 - v := by linarith
  have hleft : planarArea a c p = t * planarArea a c b := by
    rw [← hpEq, hs']
    dsimp [planarArea]
    ring
  have hright : planarArea a c p = 0 := by
    rw [← hqEq, hu']
    dsimp [planarArea]
    ring
  have hother : planarArea a c b ≠ 0 := by
    intro hz
    apply harea
    dsimp [planarArea] at hz ⊢
    nlinarith
  exact mul_ne_zero (ne_of_gt ht) hother (hleft.symm.trans hright)

/-- The exact five original sides, independent of where the face list
starts. This is a boundary-incidence statement, not a filled-region or
corner conclusion. -/
def PentagonFrontier (P : PolygonRegion cycle) (a x y b c : Nat) : Prop :=
  ∀ p ∈ frontier P.region,
    p ∈ segment ℝ (P.vertex a) (P.vertex x) ∨
    p ∈ segment ℝ (P.vertex x) (P.vertex y) ∨
    p ∈ segment ℝ (P.vertex y) (P.vertex b) ∨
    p ∈ segment ℝ (P.vertex b) (P.vertex c) ∨
    p ∈ segment ℝ (P.vertex c) (P.vertex a)

theorem PentagonFrontier.affineImage {cycle : List Nat} {P : PolygonRegion cycle}
    {a x y b c : Nat} (h : PentagonFrontier P a x y b c)
    (e : Plane ≃ᵃ[ℝ] Plane) : PentagonFrontier (P.affineImage e) a x y b c := by
  let home : Plane ≃ₜ Plane := e.toContinuousAffineEquiv.toHomeomorph
  intro p hp
  change p ∈ frontier (home '' P.region) at hp
  rw [← home.image_frontier] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have hsegment (u v : Nat) (hqseg : q ∈ segment ℝ (P.vertex u) (P.vertex v)) :
      e q ∈ segment ℝ ((P.affineImage e).vertex u) ((P.affineImage e).vertex v) := by
    change e q ∈ segment ℝ (e (P.vertex u)) (e (P.vertex v))
    have himage := image_segment ℝ e.toAffineMap (P.vertex u) (P.vertex v)
    simp only [AffineEquiv.coe_toAffineMap] at himage
    rw [← himage]
    exact Set.mem_image_of_mem e hqseg
  rcases h q hq with hax | hxy | hyb | hbc | hca
  · exact Or.inl (hsegment a x hax)
  · exact Or.inr (Or.inl (hsegment x y hxy))
  · exact Or.inr (Or.inr (Or.inl (hsegment y b hyb)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (hsegment b c hbc))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (hsegment c a hca))))

/-- A finite description of the five original oriented edges. It is
decidable even when the list starts in the middle of the named chain. -/
def PentagonBoundaryEdges (cycle : List Nat) (a x y b c : Nat) : Prop :=
  ∀ i : Fin cycle.length,
    let u := cycle.getD i.val 0
    let v := cycle.getD ((i.val + 1) % cycle.length) 0
    (u = a ∧ v = x) ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = b) ∨
      (u = b ∧ v = c) ∨ (u = c ∧ v = a)

instance (cycle : List Nat) (a x y b c : Nat) :
    Decidable (PentagonBoundaryEdges cycle a x y b c) := by
  unfold PentagonBoundaryEdges
  infer_instance

theorem pentagonFrontier_of_boundaryEdges {cycle : List Nat}
    (P : PolygonRegion cycle) (a x y b c : Nat)
    (h : PentagonBoundaryEdges cycle a x y b c) : PentagonFrontier P a x y b c := by
  intro p hp
  rw [P.frontier_eq] at hp
  obtain ⟨i, hi, hpi⟩ := hp
  rcases h ⟨i, hi⟩ with hax | hxy | hyb | hbc | hca
  · exact Or.inl (by simpa only [polygonEdge, hax.1, hax.2] using hpi)
  · exact Or.inr (Or.inl (by simpa only [polygonEdge, hxy.1, hxy.2] using hpi))
  · exact Or.inr (Or.inr (Or.inl
      (by simpa only [polygonEdge, hyb.1, hyb.2] using hpi)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      (by simpa only [polygonEdge, hbc.1, hbc.2] using hpi))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      (by simpa only [polygonEdge, hca.1, hca.2] using hpi))))

private theorem normalized_pentagon_diagonal_avoids_frontier
    {cycle : List Nat} (P : PolygonRegion cycle) (a x y b c : Nat)
    (hfront : PentagonFrontier P a x y b c)
    (ha : P.vertex a = 0) (hb : P.vertex b = (1, 0)) (hc : P.vertex c = (0, 1))
    (r s u w : ℝ) (hx : P.vertex x = (r, s)) (hy : P.vertex y = (u, w))
    (hu : 0 < u) (hw : 0 ≤ w) (hyw : u + w < 1)
    (hdet : r * w - s * u ≠ 0) :
    Disjoint (openSegment ℝ (P.vertex a) (P.vertex y)) (frontier P.region) := by
  have haxy : planarArea (P.vertex a) (P.vertex y) (P.vertex x) ≠ 0 := by
    rw [ha, hy, hx]
    intro hz
    apply hdet
    dsimp [planarArea] at hz
    nlinarith
  have hyax : planarArea (P.vertex y) (P.vertex a) (P.vertex x) ≠ 0 := by
    rw [hy, ha, hx]
    intro hz
    apply hdet
    dsimp [planarArea] at hz
    nlinarith
  apply Set.disjoint_left.mpr
  intro p hp hpf
  rcases hfront p hpf with hax | hxy | hyb | hbc | hca
  · exact Set.disjoint_left.mp (openSegment_disjoint_segment_of_noncollinear _ _ _ haxy) hp hax
  · exact Set.disjoint_left.mp (openSegment_disjoint_segment_of_noncollinear _ _ _ hyax)
      (by simpa only [openSegment_symm ℝ (P.vertex y) (P.vertex a)] using hp)
      (by simpa only [segment_symm ℝ (P.vertex y) (P.vertex x)] using hxy)
  · by_cases hwzero : w = 0
    · obtain ⟨α, β, hα, hβ, hsum, hpEq⟩ := hp
      obtain ⟨γ, δ, hγ, hδ, hsum', hpEq'⟩ := hyb
      have hpfirst : p.1 = β * u := by rw [← hpEq, ha, hy]; simp
      have hpfirst' : p.1 = γ * u + δ := by rw [← hpEq', hy, hb]; simp
      have hβlt : β < 1 := by linarith
      have hult : u < 1 := by simpa only [hwzero, add_zero] using hyw
      have hsumu := congrArg (fun z : ℝ => z * u) hsum'
      nlinarith [mul_pos (sub_pos.mpr hβlt) hu,
        mul_nonneg hδ (sub_pos.mpr hult).le]
    · have hwpos : 0 < w := lt_of_le_of_ne hw (Ne.symm hwzero)
      have hyab : planarArea (P.vertex y) (P.vertex a) (P.vertex b) ≠ 0 := by
        rw [hy, ha, hb]
        dsimp [planarArea]
        nlinarith
      exact Set.disjoint_left.mp (openSegment_disjoint_segment_of_noncollinear _ _ _ hyab)
        (by simpa only [openSegment_symm ℝ (P.vertex y) (P.vertex a)] using hp) hyb
  · obtain ⟨α, β, hα, hβ, hsum, hpEq⟩ := hp
    obtain ⟨γ, δ, hγ, hδ, hsum', hpEq'⟩ := hbc
    have hpx : p.1 = β * u := by rw [← hpEq, ha, hy]; simp
    have hpy : p.2 = β * w := by rw [← hpEq, ha, hy]; simp
    have hpsum : p.1 + p.2 = 1 := by
      rw [← hpEq', hb, hc]
      dsimp
      linarith
    have hβ1 : β < 1 := by linarith
    rw [hpx, hpy] at hpsum
    nlinarith [mul_pos hβ (sub_pos.mpr hyw)]
  · obtain ⟨α, β, hα, hβ, hsum, hpEq⟩ := hp
    obtain ⟨γ, δ, hγ, hδ, hsum', hpEq'⟩ := hca
    have hpx : p.1 = β * u := by rw [← hpEq, ha, hy]; simp
    have hpx0 : p.1 = 0 := by rw [← hpEq', hc, ha]; simp
    nlinarith [mul_pos hβ hu]

/-- In normalized hull coordinates, a negative complementary turn at
`x` makes `a-y` an actual exterior diagonal. Its exterior status follows
from the exposed corner at `a`, then connectedness of the open diagonal. -/
theorem PolygonRegion.normalized_pentagon_diagonal_exterior
    {cycle : List Nat} (P : PolygonRegion cycle) (a x y b c : Nat)
    (hcornerA : CycleCorner cycle a c x) (hfront : PentagonFrontier P a x y b c)
    (ha : P.vertex a = 0) (hb : P.vertex b = (1, 0)) (hc : P.vertex c = (0, 1))
    (r s u w : ℝ) (hx : P.vertex x = (r, s)) (hy : P.vertex y = (u, w))
    (hr : 0 < r) (hs : 0 ≤ s) (hu : 0 < u) (hw : 0 ≤ w)
    (hyw : u + w < 1) (hfull : P.region ⊆ unitTriangle)
    (hdet : r * w - s * u < 0) :
    openSegment ℝ (P.vertex a) (P.vertex y) ⊆ interior P.regionᶜ := by
  have harea : planarArea (P.vertex a) (P.vertex c) (P.vertex x) ≠ 0 := by
    rw [ha, hc, hx]
    dsimp [planarArea]
    nlinarith
  obtain ⟨e, hea, hec, hex⟩ :=
    exists_corner_normalization (P.vertex a) (P.vertex c) (P.vertex x) harea
  let home : Plane ≃ₜ Plane := e.toContinuousAffineEquiv.toHomeomorph
  have hxcomb : P.vertex x = (1 - r - s) • P.vertex a + r • P.vertex b + s • P.vertex c := by
    rw [ha, hb, hc, hx]
    ext <;> simp
  have hxeq : ((0, 1) : Plane) = r • e (P.vertex b) + s • ((1, 0) : Plane) := by
    simpa only [AffineEquiv.coe_toAffineMap, hea, hec, hex, smul_zero, zero_add] using
      Minima.affine_map_of_three_point_combination e.toAffineMap (by ring) hxcomb
  have heb : e (P.vertex b) = (-s / r, 1 / r) := by
    ext
    · have hcoord := congrArg Prod.fst hxeq
      dsimp at hcoord ⊢
      apply (eq_div_iff (ne_of_gt hr)).mpr
      nlinarith
    · have hcoord := congrArg Prod.snd hxeq
      dsimp at hcoord ⊢
      apply (eq_div_iff (ne_of_gt hr)).mpr
      nlinarith
  have hycomb : P.vertex y = (1 - u - w) • P.vertex a + u • P.vertex b + w • P.vertex c := by
    rw [ha, hb, hc, hy]
    ext <;> simp
  have hey : e (P.vertex y) = (w - u * s / r, u / r) := by
    have heq := Minima.affine_map_of_three_point_combination e.toAffineMap (by ring) hycomb
    simp only [AffineEquiv.coe_toAffineMap] at heq
    rw [hea, heb, hec] at heq
    rw [heq]
    ext <;> dsimp <;> ring
  have hmin : min (e (P.vertex y)).1 (e (P.vertex y)).2 < 0 := by
    apply min_lt_iff.mpr ∘ Or.inl
    rw [hey]
    change w - u * s / r < 0
    have hquot := div_neg_of_neg_of_pos hdet hr
    convert hquot using 1 <;> field_simp [ne_of_gt hr] <;> ring
  have hbound : ∀ p ∈ (P.affineImage e).region, 0 ≤ p.1 ∨ 0 ≤ p.2 := by
    have hfull' : P.region ⊆ convexHull ℝ
        ({P.vertex b, P.vertex a, P.vertex c} : Set Plane) := by
      simpa only [ha, hb, hc, unitTriangle_eq_convexHull] using hfull
    have himage := Set.image_mono (f := e.toAffineMap) hfull'
    rw [e.toAffineMap.image_convexHull] at himage
    simp only [AffineEquiv.coe_toAffineMap, Set.image_insert_eq, Set.image_singleton] at himage
    have hconv : Convex ℝ {p : Plane | 0 ≤ p.2} :=
      (convex_Ici (0 : ℝ)).linear_preimage (LinearMap.snd ℝ ℝ ℝ)
    have hsub : convexHull ℝ
        ({e (P.vertex b), e (P.vertex a), e (P.vertex c)} : Set Plane) ⊆
        {p : Plane | 0 ≤ p.2} := by
      apply convexHull_min _ hconv
      intro p hp
      rcases hp with rfl | rfl | rfl
      · rw [heb]
        change 0 ≤ 1 / r
        exact (div_pos (by norm_num : (0 : ℝ) < 1) hr).le
      · simp [hea]
      · simp [hec]
    exact fun p hp => Or.inr (hsub (himage hp))
  have havoid := normalized_pentagon_diagonal_avoids_frontier P a x y b c hfront
    ha hb hc r s u w hx hy hu hw hyw (ne_of_lt hdet)
  have himageOpen : e '' openSegment ℝ (P.vertex a) (P.vertex y) =
      openSegment ℝ (0 : Plane) (e (P.vertex y)) := by
    have h := image_openSegment ℝ e.toAffineMap (P.vertex a) (P.vertex y)
    simpa only [AffineEquiv.coe_toAffineMap, hea] using h
  have havoid' : Disjoint (openSegment ℝ (0 : Plane) (e (P.vertex y)))
      (frontier (P.affineImage e).region) := by
    rw [← himageOpen]
    change Disjoint (home '' openSegment ℝ (P.vertex a) (P.vertex y))
      (frontier (home '' P.region))
    rw [← home.image_frontier]
    exact (Set.disjoint_image_iff home.injective).mpr havoid
  have hnew := (P.affineImage e).normalized_diagonal_exterior a c x hcornerA
    hea hec hex hbound (e (P.vertex y)) hmin havoid'
  intro p hp
  have him : e p ∈ openSegment ℝ (0 : Plane) (e (P.vertex y)) := by
    rw [← himageOpen]
    exact ⟨p, hp, rfl⟩
  have hout := hnew him
  change home p ∈ interior (home '' P.region)ᶜ at hout
  rw [← home.image_compl, ← home.image_interior] at hout
  obtain ⟨q, hq, heq⟩ := hout
  simpa only [home.injective heq] using hq

/-- A nonpositive complementary turn, including a flat marked corner,
forces the actual backward rays of the pentagonal original face. -/
theorem PolygonRegion.normalized_pentagon_reverse_rays
    {cycle : List Nat} (P : PolygonRegion cycle) (a x y b c : Nat)
    (hcornerA : CycleCorner cycle a c x) (hcornerX : CycleCorner cycle x a y)
    (hfront : PentagonFrontier P a x y b c) (hcMem : c ∈ cycle)
    (ha : P.vertex a = 0) (hb : P.vertex b = (1, 0)) (hc : P.vertex c = (0, 1))
    (r s u w : ℝ) (hx : P.vertex x = (r, s)) (hy : P.vertex y = (u, w))
    (hr : 0 < r) (hs : 0 ≤ s) (hu : 0 < u) (hw : 0 ≤ w)
    (hxs : r + s < 1) (hyw : u + w < 1) (hfull : P.region ⊆ unitTriangle)
    (hdet : r * w - s * u ≤ 0) :
    ∃ ε > 0, ∀ q : ℝ, 0 < q → q < ε →
      P.vertex x - q • (P.vertex a - P.vertex x) ∈ P.region ∧
        P.vertex x - q • (P.vertex y - P.vertex x) ∈ P.region := by
  rcases lt_or_eq_of_le hdet with hnegative | hzero
  · have hdiagonal := P.normalized_pentagon_diagonal_exterior a x y b c hcornerA hfront
      ha hb hc r s u w hx hy hr hs hu hw hyw hfull hnegative
    have harea : planarArea (P.vertex x) (P.vertex a) (P.vertex y) ≠ 0 := by
      rw [hx, ha, hy]
      intro hz
      dsimp [planarArea] at hz
      nlinarith
    have hcnot : P.vertex c ∉ convexHull ℝ
        ({P.vertex a, P.vertex x, P.vertex y} : Set Plane) := by
      have hconv : Convex ℝ {p : Plane | p.2 < 1} :=
        (convex_Iio (1 : ℝ)).linear_preimage (LinearMap.snd ℝ ℝ ℝ)
      have hsub : convexHull ℝ ({P.vertex a, P.vertex x, P.vertex y} : Set Plane) ⊆
          {p : Plane | p.2 < 1} := by
        apply convexHull_min _ hconv
        intro p hp
        rcases hp with rfl | rfl | rfl
        · simp [ha]
        · rw [hx]; dsimp; linarith
        · rw [hy]; dsimp; linarith
      intro hmem
      have hcontra := hsub hmem
      simpa only [hc, Set.mem_setOf_eq, lt_self_iff_false] using hcontra
    obtain ⟨ε, hε, hrays⟩ := P.corner_reverse_rays_of_exterior_diagonal x a y hcornerX
      harea hdiagonal (P.vertex c) (P.vertex_mem c hcMem) hcnot
    exact ⟨ε, hε, fun q hq hqε =>
      ⟨interior_subset (hrays q hq hqε).1, interior_subset (hrays q hq hqε).2⟩⟩
  · have hrlt : r < u := by
      by_contra hn
      have hur : u ≤ r := le_of_not_gt hn
      have hratio0 : 0 ≤ u / r := (div_pos hu hr).le
      have hratio1 : u / r ≤ 1 := (div_le_one hr).mpr hur
      have hyseg : P.vertex y ∈ segment ℝ (P.vertex a) (P.vertex x) := by
        refine ⟨1 - u / r, u / r, by linarith, hratio0, by ring, ?_⟩
        rw [ha, hx, hy]
        ext <;> dsimp <;> field_simp [ne_of_gt hr] <;> nlinarith
      exact P.vertex_not_mem_boundary_segment y a x hcornerX.following_mem
        hcornerA.following_edge
        (hcornerX.neighbor_distinct P.cycle_nodup P.cycle_length_ge_three).symm
        (hcornerX.center_distinct P.cycle_nodup P.cycle_length_ge_three).2.symm hyseg
    have hratio0 : 0 < r / u := div_pos hr hu
    have hratio1 : r / u < 1 := (div_lt_one hu).mpr hrlt
    apply P.flat_corner_reverse_rays x a y hcornerX (r / u) hratio0 hratio1
    rw [ha, hx, hy]
    ext <;> dsimp <;> field_simp [ne_of_gt hu] <;> nlinarith

/-- A positive complementary turn places `x` strictly in the triangle
`a-y-b`. The third coefficient is positive because otherwise the two
nonincident original edges `a-x` and `y-b` would intersect. -/
theorem PolygonRegion.normalized_pentagon_notch_coefficients
    {cycle : List Nat} (P : PolygonRegion cycle) (a x y b : Nat)
    (hcornerX : CycleCorner cycle x a y)
    (hedgeYB : Minima.boundaryEdge cycle y b = true)
    (ha : P.vertex a = 0) (hb : P.vertex b = (1, 0))
    (r s u w : ℝ) (hx : P.vertex x = (r, s)) (hy : P.vertex y = (u, w))
    (hs : 0 < s) (hw : 0 < w) (hdet : 0 < r * w - s * u) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
      P.vertex x = α • P.vertex a + β • P.vertex y + γ • P.vertex b := by
  let β := s / w
  let γ := (r * w - s * u) / w
  have hβ : 0 < β := div_pos hs hw
  have hγ : 0 < γ := div_pos hdet hw
  have hcomb : P.vertex x = β • P.vertex y + γ • P.vertex b := by
    rw [hx, hy, hb]
    ext <;> dsimp [β, γ] <;> field_simp [ne_of_gt hw] <;> ring
  have hab : a ≠ b := by
    intro heq
    have hpoint : (0 : Plane) = (1, 0) := ha.symm.trans ((congrArg P.vertex heq).trans hb)
    have hfirst := congrArg Prod.fst hpoint
    norm_num at hfirst
  have hxb : x ≠ b := by
    intro heq
    have hpoint : ((r, s) : Plane) = (1, 0) :=
      hx.symm.trans ((congrArg P.vertex heq).trans hb)
    have hsecond := congrArg Prod.snd hpoint
    dsimp at hsecond
    linarith
  have hdisjoint := P.simple_boundary.disjoint_boundary_segments a x y b
    hcornerX.preceding_mem hcornerX.center_mem hcornerX.preceding_edge hedgeYB
    (hcornerX.neighbor_distinct P.cycle_nodup P.cycle_length_ge_three) hab
    (hcornerX.center_distinct P.cycle_nodup P.cycle_length_ge_three).2 hxb
  have hα : 0 < 1 - β - γ := by
    by_contra hn
    have hsum : 1 ≤ β + γ := by linarith [le_of_not_gt hn]
    let k := β + γ
    have hk : 0 < k := add_pos hβ hγ
    let p := (1 / k) • P.vertex x
    have hpk : 1 / k ≤ 1 := (div_le_one hk).mpr hsum
    have hpax : p ∈ segment ℝ (P.vertex a) (P.vertex x) := by
      refine ⟨1 - 1 / k, 1 / k, by linarith, (div_pos (by norm_num) hk).le,
        by ring, ?_⟩
      simp only [ha, smul_zero, zero_add]
      rfl
    have hpyb : p ∈ segment ℝ (P.vertex y) (P.vertex b) := by
      refine ⟨β / k, γ / k, (div_pos hβ hk).le, (div_pos hγ hk).le, ?_, ?_⟩
      · dsimp [k]
        field_simp [ne_of_gt (add_pos hβ hγ)]
      · change (β / k) • P.vertex y + (γ / k) • P.vertex b =
          (1 / k) • P.vertex x
        rw [hcomb]
        ext <;> dsimp <;> ring
    exact Set.disjoint_left.mp hdisjoint hpax hpyb
  refine ⟨1 - β - γ, β, γ, hα, hβ, hγ, by ring, ?_⟩
  simpa only [ha, smul_zero, zero_add] using hcomb

/-- The complementary notch is strict when the original pentagon cannot
contain the backward extension of `x-a`. Coordinates are derived from the
actual hull triangle, and the local side of the face is derived from its
filled region. The next theorem discharges the ray exclusion using the
other face of an embedded surface. -/
theorem PolygonRegion.pentagon_notch_coefficients_of_no_reverse_ray
    {cycle : List Nat} (P : PolygonRegion cycle) (a x y b c : Nat)
    (hcornerA : CycleCorner cycle a c x) (hcornerX : CycleCorner cycle x a y)
    (hedgeYB : Minima.boundaryEdge cycle y b = true)
    (hfront : PentagonFrontier P a x y b c) (hcMem : c ∈ cycle)
    (harea : planarArea (P.vertex a) (P.vertex b) (P.vertex c) ≠ 0)
    (hfull : P.region ⊆ convexHull ℝ
      ({P.vertex a, P.vertex b, P.vertex c} : Set Plane))
    (hX : ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
      P.vertex x = α • P.vertex a + β • P.vertex b + γ • P.vertex c)
    (hY : ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
      P.vertex y = α • P.vertex a + β • P.vertex b + γ • P.vertex c)
    (hno : ¬ ∃ ε > 0, ∀ q : ℝ, 0 < q → q < ε →
      AffineMap.lineMap (P.vertex x) (P.vertex a) (-q) ∈ P.region) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
      P.vertex x = α • P.vertex a + β • P.vertex y + γ • P.vertex b := by
  obtain ⟨αx, βx, γx, hαx, hβx, hγx, hsumx, hx⟩ := hX
  obtain ⟨αy, βy, γy, hαy, hβy, hγy, hsumy, hy⟩ := hY
  obtain ⟨e, hea, heb, hec⟩ :=
    exists_corner_normalization (P.vertex a) (P.vertex b) (P.vertex c) harea
  let Q := P.affineImage e
  have hxe : Q.vertex x = (βx, γx) := by
    have heq := Minima.affine_map_of_three_point_combination e.toAffineMap hsumx hx
    change e (P.vertex x) = (βx, γx)
    simp only [AffineEquiv.coe_toAffineMap] at heq
    rw [heq, hea, heb, hec]
    ext <;> simp
  have hye : Q.vertex y = (βy, γy) := by
    have heq := Minima.affine_map_of_three_point_combination e.toAffineMap hsumy hy
    change e (P.vertex y) = (βy, γy)
    simp only [AffineEquiv.coe_toAffineMap] at heq
    rw [heq, hea, heb, hec]
    ext <;> simp
  have hunit : convexHull ℝ ({(0 : Plane), (1, 0), (0, 1)} : Set Plane) = unitTriangle := by
    rw [unitTriangle_eq_convexHull]
    congr 1
    ext p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hfullQ : Q.region ⊆ unitTriangle := by
    rintro p ⟨q, hq, rfl⟩
    have himage := Set.mem_image_of_mem e.toAffineMap (hfull hq)
    rw [e.toAffineMap.image_convexHull] at himage
    simpa only [AffineEquiv.coe_toAffineMap, Set.image_insert_eq, Set.image_singleton, hea, heb, hec, hunit] using himage
  have hdet : 0 < βx * γy - γx * βy := by
    by_contra hn
    obtain ⟨ε, hε, hrays⟩ := Q.normalized_pentagon_reverse_rays a x y b c
      hcornerA hcornerX (hfront.affineImage e) hcMem hea heb hec
      βx γx βy γy hxe hye hβx hγx.le hβy hγy (by linarith) (by linarith)
      hfullQ (le_of_not_gt hn)
    apply hno
    refine ⟨ε, hε, ?_⟩
    intro q hq hqε
    have himage : AffineMap.lineMap (e (P.vertex x)) (e (P.vertex a)) (-q) ∈
        e '' P.region := by
      simpa only [Q, PolygonRegion.affineImage_vertex, PolygonRegion.affineImage_region,
        reverse_point_eq_lineMap] using (hrays q hq hqε).1
    rw [← e.apply_lineMap] at himage
    obtain ⟨p, hp, heq⟩ := himage
    simpa only [e.injective heq] using hp
  have hγypos : 0 < γy := by
    by_contra hn
    have hz : γy = 0 := le_antisymm (le_of_not_gt hn) hγy
    rw [hz, mul_zero, zero_sub] at hdet
    nlinarith [mul_pos hγx hβy]
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hpoint⟩ :=
    Q.normalized_pentagon_notch_coefficients a x y b hcornerX hedgeYB hea heb
      βx γx βy γy hxe hye hγx hγypos hdet
  refine ⟨α, β, γ, hα, hβ, hγ, hsum, ?_⟩
  have hpoint' : e (P.vertex x) =
      α • e (P.vertex a) + β • e (P.vertex y) + γ • e (P.vertex b) := hpoint
  have hback := Minima.affine_map_of_three_point_combination e.symm.toAffineMap hsum hpoint'
  simpa using hback

/-- The flat missing-side case gives zero weight at the other omitted
point. Otherwise the same geometric proof gives three strictly positive
weights. In both cases the two outer weights are strictly positive. -/
theorem PolygonRegion.pentagon_weak_notch_coefficients_of_no_reverse_ray
    {cycle : List Nat} (P : PolygonRegion cycle) (a x y b c : Nat)
    (hcornerA : CycleCorner cycle a c x) (hcornerX : CycleCorner cycle x a y)
    (hedgeYB : Minima.boundaryEdge cycle y b = true)
    (hfront : PentagonFrontier P a x y b c) (hcMem : c ∈ cycle)
    (harea : planarArea (P.vertex a) (P.vertex b) (P.vertex c) ≠ 0)
    (hfull : P.region ⊆ convexHull ℝ
      ({P.vertex a, P.vertex b, P.vertex c} : Set Plane))
    (hX : ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
      P.vertex x = α • P.vertex a + β • P.vertex b + γ • P.vertex c)
    (hY : ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
      P.vertex y = α • P.vertex a + β • P.vertex b + γ • P.vertex c)
    (hno : ¬ ∃ ε > 0, ∀ q : ℝ, 0 < q → q < ε →
      AffineMap.lineMap (P.vertex x) (P.vertex a) (-q) ∈ P.region) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
      P.vertex x = α • P.vertex a + β • P.vertex b + γ • P.vertex y := by
  obtain ⟨αx, βx, γx, hαx, hβx, hγx, hsumx, hx⟩ := hX
  by_cases hz : γx = 0
  · refine ⟨αx, βx, 0, hαx, hβx, le_rfl, ?_, ?_⟩
    · simpa only [hz] using hsumx
    · simpa only [hz, zero_smul, add_zero] using hx
  · have hγxpos : 0 < γx := lt_of_le_of_ne hγx (Ne.symm hz)
    obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hpoint⟩ :=
      P.pentagon_notch_coefficients_of_no_reverse_ray a x y b c hcornerA hcornerX
        hedgeYB hfront hcMem harea hfull ⟨αx, βx, γx, hαx, hβx, hγxpos, hsumx, hx⟩ hY hno
    exact ⟨α, γ, β, hα, hγ, hβ.le, by linarith,
      by simpa only [add_assoc, add_comm (β • P.vertex y) (γ • P.vertex b)] using hpoint⟩

/-- An actual triangular-hull corner on the other face of the edge
forces the complementary pentagon notch to be strict. The only contact
hypothesis is the prescribed geometric face intersection. -/
theorem pentagon_notch_coefficients_of_shared_triangular_corner
    {first second : List Nat} (P : PolygonRegion first) (Q : PolygonRegion second)
    (a x y b c : Nat)
    (hcornerA : CycleCorner first a c x) (hcornerX : CycleCorner first x a y)
    (hedgeYB : Minima.boundaryEdge first y b = true)
    (hfront : PentagonFrontier P a x y b c) (hcMem : c ∈ first)
    (harea : planarArea (P.vertex a) (P.vertex b) (P.vertex c) ≠ 0)
    (hfull : P.region ⊆ convexHull ℝ
      ({P.vertex a, P.vertex b, P.vertex c} : Set Plane))
    (hX : ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
      P.vertex x = α • P.vertex a + β • P.vertex b + γ • P.vertex c)
    (hY : ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
      P.vertex y = α • P.vertex a + β • P.vertex b + γ • P.vertex c)
    (hQ : TriangularHullCorner Q x)
    (hedgeQ : Minima.boundaryEdge second x a = true)
    (chartP chartQ : Plane →ᵃ[ℝ] Minima.Space)
    (pointX pointA : Minima.Space) (hne : pointX ≠ pointA)
    (hPx : chartP (P.vertex x) = pointX) (hPa : chartP (P.vertex a) = pointA)
    (hQx : chartQ (Q.vertex x) = pointX) (hQa : chartQ (Q.vertex a) = pointA)
    (hmeet : chartP '' P.region ∩ chartQ '' Q.region ⊆ segment ℝ pointX pointA) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
      P.vertex x = α • P.vertex a + β • P.vertex y + γ • P.vertex b := by
  apply P.pentagon_notch_coefficients_of_no_reverse_ray a x y b c hcornerA hcornerX
    hedgeYB hfront hcMem harea hfull hX
    (by obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hpoint⟩ := hY
        exact ⟨α, β, γ, hα, hβ, hγ.le, hsum, hpoint⟩)
  intro hray
  have hax : a ≠ x :=
    (hcornerX.center_distinct P.cycle_nodup P.cycle_length_ge_three).1.symm
  exact shared_edge_reverse_rays_impossible P Q x a hray
    (hQ.reverse_ray a hax hedgeQ) chartP chartQ pointX pointA hne hPx hPa hQx hQa hmeet

end Ununfoldability.Vertex

end
