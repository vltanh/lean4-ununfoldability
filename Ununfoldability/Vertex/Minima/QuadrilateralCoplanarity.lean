module

public import Ununfoldability.Vertex.Minima.TetrahedralSupport
public import Mathlib.Analysis.Convex.Radon

@[expose] public section

noncomputable section

/-!
# The actual quadrilateral version of the local coplanarity test

Radon's theorem gives a crossing pairing of any four distinct planar
extreme points. Extremality excludes the singleton-versus-triple cases.
Original boundary-edge simplicity excludes one of the three pairings;
either remaining pairing gives the same strict sign for an affine height
at the two vertices opposite the first original edge. This proves the
spatial coplanarity test without assuming a scalar sign or a hull order.
Uncompiled draft.
-/

namespace Ununfoldability.Vertex.Minima

open Set

private theorem four_partition_cases (s : Finset (Fin 4)) :
    s = ∅ ∨ s = Finset.univ ∨
      (∃ i, s = {i} ∨ sᶜ = {i}) ∨
      (s = {0, 1} ∧ sᶜ = {2, 3}) ∨
      (s = {0, 2} ∧ sᶜ = {1, 3}) ∨
      (s = {0, 3} ∧ sᶜ = {1, 2}) ∨
      (s = {2, 3} ∧ sᶜ = {0, 1}) ∨
      (s = {1, 3} ∧ sᶜ = {0, 2}) ∨
      (s = {1, 2} ∧ sᶜ = {0, 3}) := by
  revert s
  decide +kernel

/-- Four distinct extreme points of a planar hull have one of the three
possible crossing pairings. Neither cyclic order nor an intersection
witness is assumed. -/
theorem four_planar_extreme_points_cross
    (p : Fin 4 → Plane) (hinjective : Function.Injective p)
    (hextreme : ∀ i, p i ∈ (convexHull ℝ (Set.range p)).extremePoints ℝ) :
    (openSegment ℝ (p 0) (p 1) ∩ openSegment ℝ (p 2) (p 3)).Nonempty ∨
      (openSegment ℝ (p 0) (p 2) ∩ openSegment ℝ (p 1) (p 3)).Nonempty ∨
      (openSegment ℝ (p 0) (p 3) ∩ openSegment ℝ (p 1) (p 2)).Nonempty := by
  classical
  have hdependent : ¬ AffineIndependent ℝ p := by
    intro h
    have hcard := h.card_le_finrank_succ
    have hdim := Submodule.finrank_le (vectorSpan ℝ (Set.range p))
    simp only [Fintype.card_fin] at hcard
    norm_num [Plane] at hdim
    omega
  obtain ⟨I, z, hzI, hzIc⟩ := Convex.radon_partition hdependent
  let s : Finset (Fin 4) := I.toFinset
  have hs : (s : Set (Fin 4)) = I := by simp [s]
  have hsc : ((sᶜ : Finset (Fin 4)) : Set (Fin 4)) = Iᶜ := by simp [s]
  have hz : z ∈ convexHull ℝ (p '' (s : Set (Fin 4))) := by simpa only [hs] using hzI
  have hzc : z ∈ convexHull ℝ (p '' ((sᶜ : Finset (Fin 4)) : Set (Fin 4))) := by
    simpa only [hsc] using hzIc
  have havoid (i : Fin 4) (t : Finset (Fin 4)) (hi : i ∉ t) :
      p i ∉ convexHull ℝ (p '' (t : Set (Fin 4))) := by
    intro hp
    apply omitted_local_hull_point_not_global_extreme (globalVertices := Set.range p)
      (by rintro _ ⟨j, _, rfl⟩; exact Set.mem_range_self j) hp ?_ (hextreme i)
    rintro ⟨j, hj, heq⟩
    exact hi (hinjective heq ▸ hj)
  have hopen (t u : Finset (Fin 4)) (hdisjoint : Disjoint t u)
      (hzt : z ∈ convexHull ℝ (p '' (t : Set (Fin 4))))
      (hzu : z ∈ convexHull ℝ (p '' (u : Set (Fin 4))))
      (i j : Fin 4) (ht : t = {i, j}) :
      z ∈ openSegment ℝ (p i) (p j) := by
    have hinot : i ∉ u := fun hi =>
      Finset.disjoint_left.mp hdisjoint (by simp [ht]) hi
    have hjnot : j ∉ u := fun hj =>
      Finset.disjoint_left.mp hdisjoint (by simp [ht]) hj
    apply mem_openSegment_of_ne_left_right
    · intro heq
      exact havoid i u hinot (by simpa only [← heq] using hzu)
    · intro heq
      exact havoid j u hjnot (by simpa only [← heq] using hzu)
    · simpa only [ht, Finset.coe_insert, Finset.coe_singleton,
        Set.image_insert_eq, Set.image_singleton, convexHull_pair] using hzt
  have hd : Disjoint s sᶜ := disjoint_compl_right
  have hdc : Disjoint sᶜ s := hd.symm
  rcases four_partition_cases s with h | h | ⟨i, h | h⟩ |
    ⟨h01, h23⟩ | ⟨h02, h13⟩ | ⟨h03, h12⟩ |
    ⟨h23, h01⟩ | ⟨h13, h02⟩ | ⟨h12, h03⟩
  · simp [h] at hz
  · simp [h] at hzc
  · have heq : z = p i := by simpa only [h, Finset.coe_singleton,
      Set.image_singleton, convexHull_singleton, Set.mem_singleton_iff] using hz
    exact False.elim (havoid i sᶜ (by simp [h]) (by simpa only [heq] using hzc))
  · have heq : z = p i := by simpa only [h, Finset.coe_singleton,
      Set.image_singleton, convexHull_singleton, Set.mem_singleton_iff] using hzc
    have hinot : i ∉ s := by
      have hi : i ∈ sᶜ := by simp [h]
      simpa only [Finset.mem_compl] using hi
    exact False.elim (havoid i s hinot (by simpa only [heq] using hz))
  · exact Or.inl ⟨z, hopen s sᶜ hd hz hzc 0 1 h01, hopen sᶜ s hdc hzc hz 2 3 h23⟩
  · exact Or.inr (Or.inl
      ⟨z, hopen s sᶜ hd hz hzc 0 2 h02, hopen sᶜ s hdc hzc hz 1 3 h13⟩)
  · exact Or.inr (Or.inr
      ⟨z, hopen s sᶜ hd hz hzc 0 3 h03, hopen sᶜ s hdc hzc hz 1 2 h12⟩)
  · exact Or.inl ⟨z, hopen sᶜ s hdc hzc hz 0 1 h01, hopen s sᶜ hd hz hzc 2 3 h23⟩
  · exact Or.inr (Or.inl
      ⟨z, hopen sᶜ s hdc hzc hz 0 2 h02, hopen s sᶜ hd hz hzc 1 3 h13⟩)
  · exact Or.inr (Or.inr
      ⟨z, hopen sᶜ s hdc hzc hz 0 3 h03, hopen s sᶜ hd hz hzc 1 2 h12⟩)

private theorem fourth_mem_of_crossing
    (reference : AffineSubspace ℝ Space) {a b c d : Space}
    (ha : a ∈ reference) (hb : b ∈ reference) (hc : c ∈ reference)
    (hcross : (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty) :
    d ∈ reference := by
  by_contra hd
  obtain ⟨height, hzero, hnonzero⟩ := exists_reference_height_ne_at reference ha hd
  obtain ⟨z, ⟨alpha, beta, _, _, hsum, hpoint⟩,
    ⟨gamma, delta, _, hdelta, hsum', hpoint'⟩⟩ := hcross
  have hleft := affine_height_of_two_point_combination height hsum hpoint.symm
  have hright := affine_height_of_two_point_combination height hsum' hpoint'.symm
  have hproduct : delta * height d = 0 := by
    have heq := hleft.symm.trans hright
    simpa only [hzero a ha, hzero b hb, hzero c hc, mul_zero, zero_add] using heq.symm
  exact hnonzero ((mul_eq_zero.mp hproduct).resolve_left (ne_of_gt hdelta))

/-- Any three of the four actual extreme hull points determine the face
plane. This version only asserts containment in a supplied affine subspace,
so it also applies after a spatial coplanarity test. -/
theorem fourth_extreme_point_mem_affineSubspace
    (p : Fin 4 → Plane) (hinjective : Function.Injective p)
    (hextreme : ∀ i, p i ∈ (convexHull ℝ (Set.range p)).extremePoints ℝ)
    (chart : Plane →ᵃ[ℝ] Space) (reference : AffineSubspace ℝ Space)
    (h0 : chart (p 0) ∈ reference) (h1 : chart (p 1) ∈ reference)
    (h2 : chart (p 2) ∈ reference) :
    chart (p 3) ∈ reference := by
  have hmap {i j k l : Fin 4}
      (hcross : (openSegment ℝ (p i) (p j) ∩ openSegment ℝ (p k) (p l)).Nonempty) :
      (openSegment ℝ (chart (p i)) (chart (p j)) ∩
        openSegment ℝ (chart (p k)) (chart (p l))).Nonempty := by
    obtain ⟨z, hz, hz'⟩ := hcross
    refine ⟨chart z, ?_, ?_⟩
    · rw [← AffineMap.image_openSegment]
      exact ⟨z, hz, rfl⟩
    · rw [← AffineMap.image_openSegment]
      exact ⟨z, hz', rfl⟩
  rcases four_planar_extreme_points_cross p hinjective hextreme with h | h | h
  · exact fourth_mem_of_crossing reference h0 h1 h2 (hmap h)
  · exact fourth_mem_of_crossing reference h0 h2 h1 (hmap h)
  · obtain ⟨z, hz03, hz12⟩ := hmap h
    exact fourth_mem_of_crossing reference h1 h2 h0 ⟨z, hz12, hz03⟩

/-- The simple original boundary keeps two edges with disjoint original
endpoints disjoint as actual closed segments. -/
theorem simple_boundary_disjoint_edges
    {cycle : List Nat} {point : Nat → Plane}
    (h : SimplePolygonBoundary cycle point) (i j : Nat)
    (hi : i < cycle.length) (hj : j < cycle.length)
    (h00 : cycle.getD i 0 ≠ cycle.getD j 0)
    (h01 : cycle.getD i 0 ≠ cycle.getD ((j + 1) % cycle.length) 0)
    (h10 : cycle.getD ((i + 1) % cycle.length) 0 ≠ cycle.getD j 0)
    (h11 : cycle.getD ((i + 1) % cycle.length) 0 ≠
      cycle.getD ((j + 1) % cycle.length) 0) :
    Disjoint (polygonEdge cycle point i) (polygonEdge cycle point j) := by
  apply Set.disjoint_left.mpr
  intro z hzi hzj
  have hij : i ≠ j := by intro heq; exact h00 (congrArg (fun k => cycle.getD k 0) heq)
  rcases h.edge_meet i hi j hj hij z hzi hzj with heq | heq
  · exact h.vertex_not_mem_edge _ j (polygon_getD_mem cycle i hi) hj h00 h01
      (by simpa only [heq] using hzj)
  · have hib : (i + 1) % cycle.length < cycle.length := Nat.mod_lt _ (by omega)
    exact h.vertex_not_mem_edge _ j (polygon_getD_mem cycle _ hib) hj h10 h11
      (by simpa only [heq] using hzj)

/-- Finite boundary-edge predicates suffice to apply the preceding actual
segment disjointness theorem, regardless of their orientations in the cycle. -/
theorem simple_boundary_disjoint_segments
    {cycle : List Nat} {point : Nat → Plane}
    (h : SimplePolygonBoundary cycle point) {a b d y : Nat}
    (hab : boundaryEdge cycle a b = true) (hdy : boundaryEdge cycle d y = true)
    (had : a ≠ d) (hay : a ≠ y) (hbd : b ≠ d) (hby : b ≠ y) :
    Disjoint (segment ℝ (point a) (point b)) (segment ℝ (point d) (point y)) := by
  obtain ⟨i, hi, hiends⟩ := (boundaryEdge_true_iff cycle a b).mp hab
  obtain ⟨j, hj, hjends⟩ := (boundaryEdge_true_iff cycle d y).mp hdy
  rcases hiends with ⟨hia, hib⟩ | ⟨hib, hia⟩ <;>
    rcases hjends with ⟨hjd, hjy⟩ | ⟨hjy, hjd⟩
  all_goals
    have hd := simple_boundary_disjoint_edges h i j hi hj
      (by simp only [hia, hib, hjd, hjy]; assumption)
      (by simp only [hia, hib, hjd, hjy]; assumption)
      (by simp only [hia, hib, hjd, hjy]; assumption)
      (by simp only [hia, hib, hjd, hjy]; assumption)
    simpa only [polygonEdge, hia, hib, hjd, hjy, segment_symm ℝ (point b) (point a),
      segment_symm ℝ (point y) (point d)] using hd

private theorem positive_height_of_crossing
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (height : E →ᵃ[ℝ] ℝ) {a b d y : E}
    (ha : height a = 0) (hb : height b = 0) (hd : 0 < height d)
    (hcross : (openSegment ℝ a d ∩ openSegment ℝ b y).Nonempty) :
    0 < height y := by
  obtain ⟨z, ⟨alpha, beta, ha', hb', hsum, hpoint⟩,
    ⟨gamma, delta, hc', hd', hsum', hpoint'⟩⟩ := hcross
  have hleft := affine_height_of_two_point_combination height hsum hpoint.symm
  have hright := affine_height_of_two_point_combination height hsum' hpoint'.symm
  have heq : beta * height d = delta * height y := by
    simpa only [ha, hb, mul_zero, zero_add] using hleft.symm.trans hright
  have hproduct : 0 < delta * height y := by
    rw [← heq]
    exact mul_pos hb' hd
  exact (mul_pos_iff_of_pos_left hd').mp hproduct

/-- The weak form also retains a zero-height limiting case. -/
theorem nonnegative_height_of_crossing
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (height : E →ᵃ[ℝ] ℝ) {a b d y : E}
    (ha : height a = 0) (hb : height b = 0) (hd : 0 ≤ height d)
    (hcross : (openSegment ℝ a d ∩ openSegment ℝ b y).Nonempty) :
    0 ≤ height y := by
  obtain ⟨z, ⟨alpha, beta, ha', hb', hsum, hpoint⟩,
    ⟨gamma, delta, hc', hd', hsum', hpoint'⟩⟩ := hcross
  have hleft := affine_height_of_two_point_combination height hsum hpoint.symm
  have hright := affine_height_of_two_point_combination height hsum' hpoint'.symm
  have heq : beta * height d = delta * height y := by
    simpa only [ha, hb, mul_zero, zero_add] using hleft.symm.trans hright
  have hproduct : 0 ≤ delta * height y := by
    rw [← heq]
    exact mul_nonneg hb'.le hd
  exact (mul_nonneg_iff_of_pos_left hd').mp hproduct

/-- An actual convex quadrilateral has a weak support pair joining two
adjacent original vertices. This includes parallelograms and other cases
in which supporting extrema occur along an entire original edge. -/
theorem quadrilateral_adjacent_geometric_support
    {g : Incidence} (geom : FaceGeometry g) (f : Fin g.faces.length)
    (a b d y : Nat)
    (hinjective : Function.Injective
      (![geom.vertex f a, geom.vertex f b, geom.vertex f d, geom.vertex f y] : Fin 4 → Plane))
    (hextreme : ∀ i : Fin 4,
      (![geom.vertex f a, geom.vertex f b, geom.vertex f d, geom.vertex f y] : Fin 4 → Plane) i ∈
        (convexHull ℝ (Set.range
          (![geom.vertex f a, geom.vertex f b, geom.vertex f d, geom.vertex f y] : Fin 4 → Plane))).extremePoints ℝ)
    (hedges : Disjoint (segment ℝ (geom.vertex f a) (geom.vertex f b))
      (segment ℝ (geom.vertex f d) (geom.vertex f y)))
    (hface : geom.region f ⊆ convexHull ℝ
      ({geom.vertex f a, geom.vertex f b, geom.vertex f d, geom.vertex f y} : Set Plane)) :
    GeometricSupportPair geom f a y ∨ GeometricSupportPair geom f b d := by
  let p : Fin 4 → Plane :=
    ![geom.vertex f a, geom.vertex f b, geom.vertex f d, geom.vertex f y]
  have hmixed : (openSegment ℝ (p 0) (p 2) ∩ openSegment ℝ (p 1) (p 3)).Nonempty ∨
      (openSegment ℝ (p 1) (p 2) ∩ openSegment ℝ (p 0) (p 3)).Nonempty := by
    rcases four_planar_extreme_points_cross p hinjective hextreme with h | h | h
    · obtain ⟨z, hz, hz'⟩ := h
      exact False.elim (Set.disjoint_left.mp hedges
        (openSegment_subset_segment ℝ _ _ hz) (openSegment_subset_segment ℝ _ _ hz'))
    · exact Or.inl h
    · obtain ⟨z, hz, hz'⟩ := h
      exact Or.inr ⟨z, hz', hz⟩
  let L := planarSideFunctional (p 0) (p 1)
  have hL : L ≠ 0 := by
    intro hz
    have hx := congrArg (fun ell : StrongDual ℝ Plane => ell (1, 0)) hz
    have hy := congrArg (fun ell : StrongDual ℝ Plane => ell (0, 1)) hz
    simp [L, planarSideFunctional] at hx hy
    have heq : p 0 = p 1 := by
      apply Prod.ext
      · linarith
      · linarith
    have h01 := hinjective heq
    norm_num at h01
  have hequal : L (p 0) = L (p 1) := planarSideFunctional_equal _ _
  have havailable (L : StrongDual ℝ Plane) (hL : L ≠ 0)
      (hequal : L (p 0) = L (p 1)) (hd : L (p 0) ≤ L (p 2)) :
      GeometricSupportPair geom f a y ∨ GeometricSupportPair geom f b d := by
    let height : Plane →ᵃ[ℝ] ℝ :=
      L.toLinearMap.toAffineMap - AffineMap.const ℝ Plane (L (p 0))
    have h0 : height (p 0) = 0 := by simp [height]
    have h1 : height (p 1) = 0 := by simp [height, ← hequal]
    have hd' : 0 ≤ height (p 2) := by simpa [height] using sub_nonneg.mpr hd
    have hy : L (p 0) ≤ L (p 3) := by
      have hy' : 0 ≤ height (p 3) := by
        rcases hmixed with h | h
        · exact nonnegative_height_of_crossing height h0 h1 hd' h
        · exact nonnegative_height_of_crossing height h1 h0 hd' h
      exact sub_nonneg.mp (by simpa [height] using hy')
    rcases le_total (L (p 2)) (L (p 3)) with hdy | hyd
    · have hbounds : ∀ z ∈ geom.region f, L (p 0) ≤ L z ∧ L z ≤ L (p 3) := by
        intro z hz
        apply linear_bounds_on_convexHull L.toLinearMap
          ({p 0, p 1, p 2, p 3} : Set Plane) (L (p 0)) (L (p 3))
          ?_ z (hface hz)
        intro q hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact ⟨le_rfl, hy⟩
        · simpa only [← hequal] using (show L (p 0) ≤ L (p 0) ∧ L (p 0) ≤ L (p 3) from ⟨le_rfl, hy⟩)
        · exact ⟨hd, hdy⟩
        · exact ⟨hy, le_rfl⟩
      exact Or.inl (geometricSupportPair_of_functional geom f a y L hL
        (fun z hz => (hbounds z hz).1) (fun z hz => (hbounds z hz).2))
    · apply Or.inr
      have hbounds : ∀ z ∈ geom.region f, L (p 1) ≤ L z ∧ L z ≤ L (p 2) := by
        intro z hz
        apply linear_bounds_on_convexHull L.toLinearMap
          ({p 0, p 1, p 2, p 3} : Set Plane) (L (p 1)) (L (p 2)) ?_ z (hface hz)
        intro q hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact ⟨hequal.symm.le, hd⟩
        · exact ⟨le_rfl, by simpa only [← hequal] using hd⟩
        · exact ⟨by simpa only [← hequal] using hd, le_rfl⟩
        · exact ⟨by simpa only [← hequal] using hy, hyd⟩
      exact geometricSupportPair_of_functional geom f b d L hL
        (fun z hz => (hbounds z hz).1) (fun z hz => (hbounds z hz).2)
  rcases le_total (L (p 0)) (L (p 2)) with hd | hd
  · exact havailable L hL hequal hd
  · exact havailable (-L) (neg_ne_zero.mpr hL)
      (by simpa using congrArg Neg.neg hequal) (by simpa using neg_le_neg hd)

/-- Spatial local coplanarity from an actual convex quadrilateral chart.
The four planar hull points are distinct and extreme; the two indicated
original boundary edges are disjoint. No affine-height sign condition is
assumed. -/
theorem local_coplanarity_of_quadrilateral_hull
    (p : Fin 4 → Plane) (hinjective : Function.Injective p)
    (hextreme : ∀ i, p i ∈ (convexHull ℝ (Set.range p)).extremePoints ℝ)
    (hedges : Disjoint (segment ℝ (p 0) (p 1)) (segment ℝ (p 2) (p 3)))
    (chart : Plane →ᵃ[ℝ] Space) {c x : Space}
    (hxabc : x ∈ convexHull ℝ ({chart (p 0), chart (p 1), c} : Set Space))
    (hxcdy : x ∈ convexHull ℝ ({c, chart (p 2), chart (p 3)} : Set Space))
    (hxc : x ≠ c) :
    chart (p 2) ∈ affineSpan ℝ ({chart (p 0), chart (p 1), c} : Set Space) := by
  have hcross := four_planar_extreme_points_cross p hinjective hextreme
  have hmixed :
      (openSegment ℝ (chart (p 0)) (chart (p 2)) ∩
        openSegment ℝ (chart (p 1)) (chart (p 3))).Nonempty ∨
      (openSegment ℝ (chart (p 1)) (chart (p 2)) ∩
        openSegment ℝ (chart (p 0)) (chart (p 3))).Nonempty := by
    rcases hcross with ⟨z, hz01, hz23⟩ | ⟨z, hz02, hz13⟩ | ⟨z, hz03, hz12⟩
    · exact False.elim (Set.disjoint_left.mp hedges
        (openSegment_subset_segment ℝ _ _ hz01) (openSegment_subset_segment ℝ _ _ hz23))
    · apply Or.inl
      refine ⟨chart z, ?_, ?_⟩
      · rw [← AffineMap.image_openSegment]
        exact ⟨z, hz02, rfl⟩
      · rw [← AffineMap.image_openSegment]
        exact ⟨z, hz13, rfl⟩
    · apply Or.inr
      refine ⟨chart z, ?_, ?_⟩
      · rw [← AffineMap.image_openSegment]
        exact ⟨z, hz12, rfl⟩
      · rw [← AffineMap.image_openSegment]
        exact ⟨z, hz03, rfl⟩
  by_contra hd
  let reference : AffineSubspace ℝ Space :=
    affineSpan ℝ ({chart (p 0), chart (p 1), c} : Set Space)
  obtain ⟨height, hzero, hnonzero⟩ := exists_reference_height_ne_at reference
    (mem_affineSpan ℝ (show chart (p 0) ∈ ({chart (p 0), chart (p 1), c} : Set Space) by simp)) hd
  have ha : height (chart (p 0)) = 0 := hzero _ (mem_affineSpan ℝ (by simp))
  have hb : height (chart (p 1)) = 0 := hzero _ (mem_affineSpan ℝ (by simp))
  have hc : height c = 0 := hzero _ (mem_affineSpan ℝ (by simp))
  have hx : height x = 0 := hzero _ (convexHull_subset_affineSpan _ hxabc)
  have impossible (height : Space →ᵃ[ℝ] ℝ)
      (ha : height (chart (p 0)) = 0) (hb : height (chart (p 1)) = 0)
      (hc : height c = 0) (hx : height x = 0) (hdpos : 0 < height (chart (p 2))) : False := by
    have hypos : 0 < height (chart (p 3)) := by
      rcases hmixed with h | h
      · exact positive_height_of_crossing height ha hb hdpos h
      · exact positive_height_of_crossing height hb ha hdpos h
    exact hxc (eq_vertex_of_zero_height_on_triangle height hc hdpos hypos hxcdy hx)
  rcases lt_or_gt_of_ne hnonzero with hneg | hpos
  · apply impossible (-height) (by simpa using congrArg Neg.neg ha)
      (by simpa using congrArg Neg.neg hb) (by simpa using congrArg Neg.neg hc)
      (by simpa using congrArg Neg.neg hx)
    simpa using neg_pos.mpr hneg
  · exact impossible height ha hb hc hx hpos

end Ununfoldability.Vertex.Minima

end
