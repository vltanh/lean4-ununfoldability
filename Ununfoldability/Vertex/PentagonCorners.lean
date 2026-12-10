module

public import Ununfoldability.Vertex.NotchGeometry

@[expose] public section

noncomputable section

/-!
# The two omitted corners of a triangular-hull pentagon

The data below record only the original boundary labels and the actual
containing hull triangle. Backward rays, flatness restrictions, and the
complementary-notch coefficient relations are derived from this data.
Uncompiled draft.
-/

namespace Ununfoldability.Vertex

open Set

def ReverseRay {cycle : List Nat} (P : PolygonRegion cycle) (v a : Nat) : Prop :=
  ∃ ε > 0, ∀ q : ℝ, 0 < q → q < ε →
    AffineMap.lineMap (P.vertex v) (P.vertex a) (-q) ∈ P.region

def BothReverseRays {cycle : List Nat} (P : PolygonRegion cycle) (v a b : Nat) : Prop :=
  ∃ ε > 0, ∀ q : ℝ, 0 < q → q < ε →
    AffineMap.lineMap (P.vertex v) (P.vertex a) (-q) ∈ P.region ∧
      AffineMap.lineMap (P.vertex v) (P.vertex b) (-q) ∈ P.region

theorem BothReverseRays.left_ray {cycle : List Nat} {P : PolygonRegion cycle}
    {v a b : Nat} (h : BothReverseRays P v a b) : ReverseRay P v a := by
  obtain ⟨ε, hε, hrays⟩ := h
  exact ⟨ε, hε, fun q hq hqε => (hrays q hq hqε).1⟩

theorem BothReverseRays.right_ray {cycle : List Nat} {P : PolygonRegion cycle}
    {v a b : Nat} (h : BothReverseRays P v a b) : ReverseRay P v b := by
  obtain ⟨ε, hε, hrays⟩ := h
  exact ⟨ε, hε, fun q hq hqε => (hrays q hq hqε).2⟩

theorem BothReverseRays.swap {cycle : List Nat} {P : PolygonRegion cycle}
    {v a b : Nat} (h : BothReverseRays P v a b) : BothReverseRays P v b a := by
  obtain ⟨ε, hε, hrays⟩ := h
  exact ⟨ε, hε, fun q hq hqε => (hrays q hq hqε).symm⟩

theorem BothReverseRays.affineImage_iff {cycle : List Nat} (P : PolygonRegion cycle)
    (e : Plane ≃ᵃ[ℝ] Plane) (v a b : Nat) :
    BothReverseRays (P.affineImage e) v a b ↔ BothReverseRays P v a b := by
  have hmem (w : Nat) (q : ℝ) :
      AffineMap.lineMap ((P.affineImage e).vertex v) ((P.affineImage e).vertex w) (-q) ∈
          (P.affineImage e).region ↔
        AffineMap.lineMap (P.vertex v) (P.vertex w) (-q) ∈ P.region := by
    change AffineMap.lineMap (e (P.vertex v)) (e (P.vertex w)) (-q) ∈ e '' P.region ↔ _
    rw [← e.apply_lineMap]
    constructor
    · rintro ⟨p, hp, heq⟩
      simpa only [e.injective heq] using hp
    · exact Set.mem_image_of_mem e
  simp only [BothReverseRays, hmem]

theorem BothReverseRays.incident_ray {cycle : List Nat} {P : PolygonRegion cycle}
    {v a b : Nat} (h : BothReverseRays P v a b)
    (hcorner : CycleCorner cycle v a b) (w : Nat) (hwv : w ≠ v)
    (hedge : Minima.boundaryEdge cycle v w = true) :
    ∃ ε > 0, ∀ q : ℝ, 0 < q → q < ε →
      AffineMap.lineMap (P.vertex v) (P.vertex w) (-q) ∈ P.region := by
  obtain ⟨ε, hε, hrays⟩ := h
  refine ⟨ε, hε, ?_⟩
  rcases hcorner.boundary_neighbor P.cycle_nodup hwv hedge with rfl | rfl
  · exact fun q hq hqε => (hrays q hq hqε).1
  · exact fun q hq hqε => (hrays q hq hqε).2

theorem PentagonFrontier.reverse {cycle : List Nat} {P : PolygonRegion cycle}
    {a x y b c : Nat} (h : PentagonFrontier P a x y b c) :
    PentagonFrontier P.reverse b y x a c := by
  intro p hp
  rcases h p hp with hax | hxy | hyb | hbc | hca
  · exact Or.inr (Or.inr (Or.inl (by simpa only [PolygonRegion.reverse, segment_symm] using hax)))
  · exact Or.inr (Or.inl (by simpa only [PolygonRegion.reverse, segment_symm] using hxy))
  · exact Or.inl (by simpa only [PolygonRegion.reverse, segment_symm] using hyb)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by simpa only [PolygonRegion.reverse, segment_symm] using hbc))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa only [PolygonRegion.reverse, segment_symm] using hca))))

/-- An actual pentagonal boundary `a-x-y-b-c-a` contained in its hull
triangle `a-b-c`. No condition describes a corner's filled sector. -/
structure TriangularHullPentagon {cycle : List Nat} (P : PolygonRegion cycle)
    (a x y b c : Nat) : Prop where
  labels_nodup : [a, x, y, b, c].Nodup
  corner_a : CycleCorner cycle a c x
  corner_x : CycleCorner cycle x a y
  corner_y : CycleCorner cycle y x b
  corner_b : CycleCorner cycle b y c
  c_mem : c ∈ cycle
  frontier : PentagonFrontier P a x y b c
  hull_containment : P.region ⊆ convexHull ℝ
    ({P.vertex a, P.vertex b, P.vertex c} : Set Plane)

theorem TriangularHullPentagon.noncollinear {cycle : List Nat} {P : PolygonRegion cycle}
    {a x y b c : Nat} (h : TriangularHullPentagon P a x y b c) :
    planarArea (P.vertex a) (P.vertex b) (P.vertex c) ≠ 0 := by
  have hspan : affineSpan ℝ ({P.vertex a, P.vertex b, P.vertex c} : Set Plane) = ⊤ :=
    affineSpan_eq_top_of_nonempty_interior
      (P.interior_nonempty.mono (interior_mono h.hull_containment))
  obtain ⟨p, hp, q, hq, r, hr, harea⟩ :=
    exists_noncollinear_triple_of_affineSpan_eq_top hspan
  intro hz
  rcases hp with rfl | rfl | rfl <;>
    rcases hq with rfl | rfl | rfl <;>
      rcases hr with rfl | rfl | rfl <;>
        apply harea <;> dsimp [planarArea] at hz ⊢ <;> nlinarith

theorem TriangularHullPentagon.reverse {cycle : List Nat} {P : PolygonRegion cycle}
    {a x y b c : Nat} (h : TriangularHullPentagon P a x y b c) :
    TriangularHullPentagon P.reverse b y x a c := by
  refine ⟨?_, h.corner_b.reverse, h.corner_y.reverse, h.corner_x.reverse,
    h.corner_a.reverse, by simpa only [List.mem_reverse] using h.c_mem, h.frontier.reverse, ?_⟩
  · have hn := h.labels_nodup
    simp_all [List.nodup_cons, ne_comm]
  · change P.region ⊆ convexHull ℝ ({P.vertex b, P.vertex a, P.vertex c} : Set Plane)
    rw [Set.insert_comm (P.vertex b) (P.vertex a)]
    exact h.hull_containment

theorem TriangularHullPentagon.affineImage {cycle : List Nat} {P : PolygonRegion cycle}
    {a x y b c : Nat} (h : TriangularHullPentagon P a x y b c)
    (e : Plane ≃ᵃ[ℝ] Plane) : TriangularHullPentagon (P.affineImage e) a x y b c := by
  refine ⟨h.labels_nodup, h.corner_a, h.corner_x, h.corner_y, h.corner_b,
    h.c_mem, h.frontier.affineImage e, ?_⟩
  rintro p ⟨q, hq, rfl⟩
  have himage := Set.mem_image_of_mem e.toAffineMap (h.hull_containment hq)
  rw [e.toAffineMap.image_convexHull] at himage
  change e q ∈ convexHull ℝ ({e (P.vertex a), e (P.vertex b), e (P.vertex c)} : Set Plane)
  simpa only [AffineEquiv.coe_toAffineMap, Set.image_insert_eq, Set.image_singleton] using himage

theorem TriangularHullPentagon.coefficients {cycle : List Nat} {P : PolygonRegion cycle}
    {a x y b c : Nat} (h : TriangularHullPentagon P a x y b c) (v : Nat)
    (hv : v = x ∨ v = y) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
      P.vertex v = α • P.vertex a + β • P.vertex b + γ • P.vertex c := by
  have hvmem : v ∈ cycle := by
    rcases hv with rfl | rfl
    · exact h.corner_x.center_mem
    · exact h.corner_y.center_mem
  have hvdistinct : v ≠ a ∧ v ≠ b ∧ v ≠ c := by
    have hn := h.labels_nodup
    rcases hv with rfl | rfl <;> simp_all [List.nodup_cons, ne_comm]
  apply Minima.exists_strict_bracketing_coefficients
    (a := P.vertex a) (b := P.vertex b) (c := P.vertex c)
  · intro heq
    apply h.noncollinear
    rw [heq]
    unfold planarArea
    ring
  · intro heq
    apply h.noncollinear
    rw [heq]
    unfold planarArea
    ring
  · intro heq
    apply h.noncollinear
    rw [heq]
    unfold planarArea
    ring
  · exact h.hull_containment (P.vertex_mem v hvmem)
  · have hnot := P.vertex_not_mem_boundary_segment v c a hvmem
      h.corner_a.preceding_edge hvdistinct.2.2 hvdistinct.1
    simpa only [segment_symm ℝ (P.vertex c) (P.vertex a)] using hnot
  · exact P.vertex_not_mem_boundary_segment v b c hvmem h.corner_b.following_edge
      hvdistinct.2.1 hvdistinct.2.2

theorem TriangularHullPentagon.normalized_backward_first
    {cycle : List Nat} {P : PolygonRegion cycle} {a x y b c : Nat}
    (h : TriangularHullPentagon P a x y b c)
    (ha : P.vertex a = 0) (hb : P.vertex b = (1, 0)) (hc : P.vertex c = (0, 1))
    (r s u w : ℝ) (hx : P.vertex x = (r, s)) (hy : P.vertex y = (u, w))
    (hr : 0 < r) (hs : 0 ≤ s) (hu : 0 < u) (hw : 0 ≤ w)
    (hxs : r + s < 1) (hyw : u + w < 1) (hdet : r * w - s * u ≤ 0) :
    BothReverseRays P x a y := by
  have hfull : P.region ⊆ unitTriangle := by
    rw [unitTriangle_eq_convexHull_origin]
    simpa only [ha, hb, hc] using h.hull_containment
  obtain ⟨ε, hε, hrays⟩ := P.normalized_pentagon_reverse_rays a x y b c
    h.corner_a h.corner_x h.frontier h.c_mem ha hb hc r s u w hx hy hr hs hu hw
    hxs hyw hfull hdet
  exact ⟨ε, hε, fun q hq hqε =>
    by simpa only [reverse_point_eq_lineMap] using hrays q hq hqε⟩

/-- The second omitted corner uses the reversed traversal and the
opposite missing-side endpoint as the normalized origin. -/
theorem TriangularHullPentagon.normalized_backward_second
    {cycle : List Nat} {P : PolygonRegion cycle} {a x y b c : Nat}
    (h : TriangularHullPentagon P a x y b c)
    (ha : P.vertex a = 0) (hb : P.vertex b = (1, 0)) (hc : P.vertex c = (0, 1))
    (r s u w : ℝ) (hx : P.vertex x = (r, s)) (hy : P.vertex y = (u, w))
    (hr : 0 < r) (hs : 0 ≤ s) (hu : 0 < u) (hw : 0 ≤ w)
    (hxs : r + s < 1) (hyw : u + w < 1)
    (hdet : r * w - s * u + s - w ≤ 0) :
    BothReverseRays P y x b := by
  have harea : planarArea (P.vertex b) (P.vertex a) (P.vertex c) ≠ 0 := by
    rw [hb, ha, hc]
    norm_num [planarArea]
  obtain ⟨e, heb, hea, hec⟩ :=
    exists_corner_normalization (P.vertex b) (P.vertex a) (P.vertex c) harea
  let Q := P.reverse.affineImage e
  have hQ : TriangularHullPentagon Q b y x a c := h.reverse.affineImage e
  have hxcomb : P.vertex x = (1 - r - s) • P.vertex a +
      r • P.vertex b + s • P.vertex c := by
    rw [hx, ha, hb, hc]
    ext <;> simp
  have hycomb : P.vertex y = (1 - u - w) • P.vertex a +
      u • P.vertex b + w • P.vertex c := by
    rw [hy, ha, hb, hc]
    ext <;> simp
  have hex : Q.vertex x = (1 - r - s, s) := by
    have heq := Minima.affine_map_of_three_point_combination e.toAffineMap (by ring) hxcomb
    change e (P.vertex x) = _
    simp only [AffineEquiv.coe_toAffineMap] at heq
    rw [heq, hea, heb, hec]
    ext <;> simp
  have hey : Q.vertex y = (1 - u - w, w) := by
    have heq := Minima.affine_map_of_three_point_combination e.toAffineMap (by ring) hycomb
    change e (P.vertex y) = _
    simp only [AffineEquiv.coe_toAffineMap] at heq
    rw [heq, hea, heb, hec]
    ext <;> simp
  have hrays := hQ.normalized_backward_first heb hea hec
    (1 - u - w) w (1 - r - s) s hey hex (by linarith) hw (by linarith) hs
    (by linarith) (by linarith) (by nlinarith)
  have hback := (BothReverseRays.affineImage_iff P.reverse e y b x).mp hrays
  exact (show BothReverseRays P y b x from hback).swap

/-- Every triangular-hull pentagon has a backward-ray corner among its
two omitted vertices, including all flat marked-vertex cases. -/
theorem TriangularHullPentagon.normalized_backward_dichotomy
    {cycle : List Nat} {P : PolygonRegion cycle} {a x y b c : Nat}
    (h : TriangularHullPentagon P a x y b c)
    (ha : P.vertex a = 0) (hb : P.vertex b = (1, 0)) (hc : P.vertex c = (0, 1))
    (r s u w : ℝ) (hx : P.vertex x = (r, s)) (hy : P.vertex y = (u, w))
    (hr : 0 < r) (hs : 0 ≤ s) (hu : 0 < u) (hw : 0 ≤ w)
    (hxs : r + s < 1) (hyw : u + w < 1) :
    BothReverseRays P x a y ∨ BothReverseRays P y x b := by
  by_cases hdet : r * w - s * u ≤ 0
  · exact Or.inl (h.normalized_backward_first ha hb hc r s u w hx hy hr hs hu hw hxs hyw hdet)
  · have hdetpos : 0 < r * w - s * u := lt_of_not_ge hdet
    have hwpos : 0 < w := by
      by_contra hn
      have hwzero : w = 0 := le_antisymm (le_of_not_gt hn) hw
      rw [hwzero, mul_zero, zero_sub] at hdetpos
      nlinarith [mul_nonneg hs hu.le]
    have hsecond : r * w - s * u + s - w < 0 := by
      by_cases hs0 : s = 0
      · have hr1 : r < 1 := by linarith
        nlinarith [mul_pos (sub_pos.mpr hr1) hwpos]
      · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
        obtain ⟨α, β, γ, hα, _, _, hsum, hpoint⟩ :=
          P.normalized_pentagon_notch_coefficients a x y b h.corner_x
            h.corner_y.following_edge ha hb r s u w hx hy hspos hwpos hdetpos
        rw [hx, ha, hy, hb] at hpoint
        have hfirst : r = β * u + γ := by simpa using congrArg Prod.fst hpoint
        have hsecond : s = β * w := by simpa using congrArg Prod.snd hpoint
        have hfirstw := congrArg (fun z : ℝ => z * w) hfirst
        have hsecondu := congrArg (fun z : ℝ => z * u) hsecond
        have hsumw := congrArg (fun z : ℝ => z * w) hsum
        nlinarith [mul_pos hα hwpos]
    exact Or.inr (h.normalized_backward_second ha hb hc r s u w hx hy hr hs hu hw
      hxs hyw hsecond.le)

/-- The dichotomy is affine-invariant; the strict bracketing coordinates
are derived from actual original-edge avoidance. -/
theorem TriangularHullPentagon.backward_dichotomy
    {cycle : List Nat} {P : PolygonRegion cycle} {a x y b c : Nat}
    (h : TriangularHullPentagon P a x y b c) :
    BothReverseRays P x a y ∨ BothReverseRays P y x b := by
  obtain ⟨αx, βx, γx, hαx, hβx, hγx, hsumx, hx⟩ := h.coefficients x (Or.inl rfl)
  obtain ⟨αy, βy, γy, hαy, hβy, hγy, hsumy, hy⟩ := h.coefficients y (Or.inr rfl)
  obtain ⟨e, hea, heb, hec⟩ :=
    exists_corner_normalization (P.vertex a) (P.vertex b) (P.vertex c) h.noncollinear
  have hex : (P.affineImage e).vertex x = (βx, γx) := by
    have heq := Minima.affine_map_of_three_point_combination e.toAffineMap hsumx hx
    change e (P.vertex x) = _
    simp only [AffineEquiv.coe_toAffineMap] at heq
    rw [heq, hea, heb, hec]
    ext <;> simp
  have hey : (P.affineImage e).vertex y = (βy, γy) := by
    have heq := Minima.affine_map_of_three_point_combination e.toAffineMap hsumy hy
    change e (P.vertex y) = _
    simp only [AffineEquiv.coe_toAffineMap] at heq
    rw [heq, hea, heb, hec]
    ext <;> simp
  have hcases := (h.affineImage e).normalized_backward_dichotomy hea heb hec
    βx γx βy γy hex hey hβx hγx hβy hγy (by linarith) (by linarith)
  rcases hcases with hfirst | hsecond
  · exact Or.inl ((BothReverseRays.affineImage_iff P e x a y).mp hfirst)
  · exact Or.inr ((BothReverseRays.affineImage_iff P e y x b).mp hsecond)

/-- If both omitted vertices lie on the missing hull side, both original
corners have backward rays. Simplicity determines their order along that
side, through the flat branch of the local corner proof. -/
theorem TriangularHullPentagon.flat_backward_both
    {cycle : List Nat} {P : PolygonRegion cycle} {a x y b c : Nat}
    (h : TriangularHullPentagon P a x y b c)
    (hxflat : P.vertex x ∈ segment ℝ (P.vertex a) (P.vertex b))
    (hyflat : P.vertex y ∈ segment ℝ (P.vertex a) (P.vertex b)) :
    BothReverseRays P x a y ∧ BothReverseRays P y x b := by
  obtain ⟨αx, βx, γx, hαx, hβx, hγx, hsumx, hx⟩ := h.coefficients x (Or.inl rfl)
  obtain ⟨αy, βy, γy, hαy, hβy, hγy, hsumy, hy⟩ := h.coefficients y (Or.inr rfl)
  obtain ⟨e, hea, heb, hec⟩ :=
    exists_corner_normalization (P.vertex a) (P.vertex b) (P.vertex c) h.noncollinear
  have hex : (P.affineImage e).vertex x = (βx, γx) := by
    have heq := Minima.affine_map_of_three_point_combination e.toAffineMap hsumx hx
    change e (P.vertex x) = _
    simp only [AffineEquiv.coe_toAffineMap] at heq
    rw [heq, hea, heb, hec]
    ext <;> simp
  have hey : (P.affineImage e).vertex y = (βy, γy) := by
    have heq := Minima.affine_map_of_three_point_combination e.toAffineMap hsumy hy
    change e (P.vertex y) = _
    simp only [AffineEquiv.coe_toAffineMap] at heq
    rw [heq, hea, heb, hec]
    ext <;> simp
  have hzero (v : Nat) (β γ : ℝ) (heq : e (P.vertex v) = (β, γ))
      (hflat : P.vertex v ∈ segment ℝ (P.vertex a) (P.vertex b)) : γ = 0 := by
    have himage := Set.mem_image_of_mem e.toAffineMap hflat
    rw [image_segment ℝ e.toAffineMap] at himage
    simp only [AffineEquiv.coe_toAffineMap, hea, heb, heq] at himage
    obtain ⟨s, t, _, _, _, hpoint⟩ := himage
    have hsnd := congrArg Prod.snd hpoint
    simpa using hsnd.symm
  have hγxzero : γx = 0 := hzero x βx γx hex hxflat
  have hγyzero : γy = 0 := hzero y βy γy hey hyflat
  have hQ := h.affineImage e
  constructor
  · apply (BothReverseRays.affineImage_iff P e x a y).mp
    exact hQ.normalized_backward_first hea heb hec βx γx βy γy hex hey
      hβx hγx hβy hγy (by linarith) (by linarith) (by simp [hγxzero, hγyzero])
  · apply (BothReverseRays.affineImage_iff P e y x b).mp
    exact hQ.normalized_backward_second hea heb hec βx γx βy γy hex hey
      hβx hγx hβy hγy (by linarith) (by linarith) (by simp [hγxzero, hγyzero])

/-- If the two omitted corners cannot both contain backward rays, at
least one omitted vertex has a strictly positive coefficient at the hull
tip. This is the nonflat input needed to recover the face's spatial plane. -/
theorem TriangularHullPentagon.exists_positive_tip_coefficient
    {cycle : List Nat} {P : PolygonRegion cycle} {a x y b c : Nat}
    (h : TriangularHullPentagon P a x y b c)
    (hnot : ¬ (BothReverseRays P x a y ∧ BothReverseRays P y x b)) :
    ∃ v : Nat, (v = x ∨ v = y) ∧ ∃ α β γ : ℝ,
      0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
        P.vertex v = α • P.vertex a + β • P.vertex b + γ • P.vertex c := by
  obtain ⟨αx, βx, γx, hαx, hβx, hγx, hsumx, hx⟩ := h.coefficients x (Or.inl rfl)
  obtain ⟨αy, βy, γy, hαy, hβy, hγy, hsumy, hy⟩ := h.coefficients y (Or.inr rfl)
  by_cases hx0 : γx = 0
  · by_cases hy0 : γy = 0
    · exfalso
      apply hnot
      apply h.flat_backward_both
      · refine ⟨αx, βx, hαx.le, hβx.le, ?_, ?_⟩
        · simpa only [hx0, add_zero] using hsumx
        · simpa only [hx0, zero_smul, add_zero] using hx.symm
      · refine ⟨αy, βy, hαy.le, hβy.le, ?_, ?_⟩
        · simpa only [hy0, add_zero] using hsumy
        · simpa only [hy0, zero_smul, add_zero] using hy.symm
    · exact ⟨y, Or.inr rfl, αy, βy, γy, hαy, hβy,
        lt_of_le_of_ne hγy (Ne.symm hy0), hsumy, hy⟩
  · exact ⟨x, Or.inl rfl, αx, βx, γx, hαx, hβx,
      lt_of_le_of_ne hγx (Ne.symm hx0), hsumx, hx⟩

theorem TriangularHullPentagon.weak_notch_coefficients
    {cycle : List Nat} {P : PolygonRegion cycle} {a x y b c : Nat}
    (h : TriangularHullPentagon P a x y b c)
    (hno : ¬ ∃ ε > 0, ∀ q : ℝ, 0 < q → q < ε →
      AffineMap.lineMap (P.vertex x) (P.vertex a) (-q) ∈ P.region) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
      P.vertex x = α • P.vertex a + β • P.vertex b + γ • P.vertex y :=
  P.pentagon_weak_notch_coefficients_of_no_reverse_ray a x y b c
    h.corner_a h.corner_x h.corner_y.following_edge h.frontier h.c_mem
    h.noncollinear h.hull_containment (h.coefficients x (Or.inl rfl))
    (h.coefficients y (Or.inr rfl)) hno

end Ununfoldability.Vertex

end
