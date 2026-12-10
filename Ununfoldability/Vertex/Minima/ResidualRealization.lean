module

public import Ununfoldability.Vertex.Minima.AffineHeight
public import Ununfoldability.Vertex.Minima.ResidualGeometry
public import Ununfoldability.Vertex.Minima.ResidualWitness
public import Ununfoldability.Vertex.Minima.GeometricModel
public import Ununfoldability.Vertex.HullSideSupport
public import Ununfoldability.Vertex.CertifiedPlacement
public import Mathlib.Data.List.GetD
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

/-!
# Actual geometry of residual completions

This module proves the actual local coplanarity test from intersecting
triangle hulls, then connects three previously separate ingredients:

* actual spatial barycentric equations imply the scalar height alternatives;
* a zero coefficient in an actual triangular face hull supplies a geometric
  support pair for the intact face;
* a geometrically available extra pair makes its checked completion trail
  produce connected rigid placements of all original faces.

The hypotheses are explicit point equations, affine-span conditions, and
face-region inclusions. No residual is declared impossible by definition.
Deriving these equations from every embedded polygonal realization, and
interpreting the placements as cuts on the original surface, remain separate.
This is an uncompiled proof draft.
-/

namespace Ununfoldability.Vertex.Minima

open Set
open scoped BigOperators

section Spatial

variable {E : Type*} [AddCommGroup E] [Module ℝ E]


/-- Separate an actual point from an affine subspace by an affine height.
Unlike a merely nonconstant functional, this height is guaranteed nonzero
at the specified point. The construction uses the dual of the quotient by
the reference direction. -/
theorem exists_reference_height_ne_at
    (reference : AffineSubspace ℝ E) {base point : E}
    (hbase : base ∈ reference) (hpoint : point ∉ reference) :
    ∃ height : E →ᵃ[ℝ] ℝ,
      (∀ x ∈ reference, height x = 0) ∧ height point ≠ 0 := by
  classical
  have hdir : point - base ∉ reference.direction := by
    intro h
    apply hpoint
    exact (AffineSubspace.vsub_right_mem_direction_iff_mem hbase point).mp
      (by simpa only [vsub_eq_sub] using h)
  obtain ⟨ell, hell, hmap⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem hdir inferInstance
  let height : E →ᵃ[ℝ] ℝ :=
    ell.toAffineMap - AffineMap.const ℝ E (ell base)
  refine ⟨height, ?_, ?_⟩
  · intro x hx
    change ell x - ell base = 0
    rw [← map_sub]
    have hxdir : x - base ∈ reference.direction := by
      simpa only [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hx hbase
    have hm := Submodule.mem_map_of_mem (f := ell) hxdir
    simpa only [hmap, Submodule.mem_bot] using hm
  · change ell point - ell base ≠ 0
    simpa only [map_sub] using hell

/-- A triangle whose other two vertices have strictly positive affine
height meets the zero plane only at its zero-height vertex. The argument
extracts nonnegative weights from actual convex-hull membership, including
the case in which the two positive-height vertices coincide. -/
theorem eq_vertex_of_zero_height_on_triangle
    (height : E →ᵃ[ℝ] ℝ) {c d y x : E}
    (hc : height c = 0) (hd : 0 < height d) (hy : 0 < height y)
    (hx : x ∈ convexHull ℝ ({c, d, y} : Set E)) (hxzero : height x = 0) :
    x = c := by
  classical
  obtain ⟨w, hwpos, hwsum, hpoint, hheight⟩ :=
    exists_convex_weights_and_height height ({c, d, y} : Finset E)
      (by simpa only [Finset.coe_insert, Finset.coe_singleton] using hx)
  have hnonneg : ∀ z ∈ ({c, d, y} : Finset E), 0 ≤ w z * height z := by
    intro z hz
    apply mul_nonneg (hwpos z hz)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · simp only [hc, le_refl]
    · exact hd.le
    · exact hy.le
  have hsumzero : ∑ z ∈ ({c, d, y} : Finset E), w z * height z = 0 := by
    rw [← hheight, hxzero]
  have hterms := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsumzero
  have hwd : w d = 0 :=
    (mul_eq_zero.mp (hterms d (by simp))).resolve_right (ne_of_gt hd)
  have hwy : w y = 0 :=
    (mul_eq_zero.mp (hterms y (by simp))).resolve_right (ne_of_gt hy)
  have hcd : c ≠ d := by
    intro h
    rw [← h, hc] at hd
    exact (lt_irrefl 0) hd
  have hcy : c ≠ y := by
    intro h
    rw [← h, hc] at hy
    exact (lt_irrefl 0) hy
  have hwc : w c = 1 := by
    by_cases hdy : d = y
    · simpa [hdy, hcy, hwy] using hwsum
    · simpa [hcd, hcy, hdy, hwd, hwy] using hwsum
  rw [hpoint]
  by_cases hdy : d = y
  · simp [hdy, hcy, hwy, hwc]
  · simp [hcd, hcy, hdy, hwd, hwy, hwc]

/-- The local coplanarity test from the residual proof, now with actual
convex hulls and spatial points. The common point `x` lies in both displayed
triangles and differs from `c`. The positive coefficient at `d` in the
actual point equation for `y` forces `d` into the affine span of `a,b,c`.
No affine height or scalar sign alternative is assumed. -/
theorem local_coplanarity_of_triangle_hulls
    {a b c d y x : E} {alpha beta delta : ℝ}
    (hsum : alpha + beta + delta = 1) (hdelta : 0 < delta)
    (hy : y = alpha • a + beta • b + delta • d)
    (hxabc : x ∈ convexHull ℝ ({a, b, c} : Set E))
    (hxcdy : x ∈ convexHull ℝ ({c, d, y} : Set E)) (hxc : x ≠ c) :
    d ∈ affineSpan ℝ ({a, b, c} : Set E) := by
  classical
  by_contra hd
  obtain ⟨height, hzero, hdheight⟩ := exists_reference_height_ne_at
    (affineSpan ℝ ({a, b, c} : Set E))
    (mem_affineSpan ℝ (show a ∈ ({a, b, c} : Set E) by simp)) hd
  have ha : height a = 0 := hzero _ (mem_affineSpan ℝ (by simp))
  have hb : height b = 0 := hzero _ (mem_affineSpan ℝ (by simp))
  have hc : height c = 0 := hzero _ (mem_affineSpan ℝ (by simp))
  have hx : height x = 0 := hzero _ (convexHull_subset_affineSpan _ hxabc)
  have hyheight : height y = delta * height d := by
    simpa only [ha, hb, mul_zero, zero_add] using
      affine_height_of_three_point_combination height hsum hy
  rcases lt_or_gt_of_ne hdheight with hdneg | hdpos
  · have hyneg : height y < 0 := by
      rw [hyheight]
      exact mul_neg_of_pos_of_neg hdelta hdneg
    apply hxc
    apply eq_vertex_of_zero_height_on_triangle (-height)
      (by simpa using hc) (by simpa using neg_pos.mpr hdneg)
      (by simpa using neg_pos.mpr hyneg) hxcdy
    simpa using hx
  · exact hxc (eq_vertex_of_zero_height_on_triangle height hc hdpos
      (by rw [hyheight]; exact mul_pos hdelta hdpos) hxcdy hx)

/-- The notch-band maximum principle applied to actual spatial points.
The outer points lie in a proper reference affine subspace; each inner
point is an actual convex combination with a strict contraction coefficient
at the next inner point. These points cannot affinely span the ambient space.
In particular, this conclusion does not assume a height functional or a
nonzero-height alternative as an input. -/
theorem notch_band_not_full_affineSpan {ι κ : Type*} [Fintype ι]
    (outer : κ → E) (inner : ι → E)
    (reference : AffineSubspace ℝ E)
    (hne : (reference : Set E).Nonempty) (hproper : reference ≠ ⊤)
    (houter : ∀ j, outer j ∈ reference)
    (left right : ι → κ) (next : ι → ι)
    (alpha beta gamma : ι → ℝ)
    (halpha : ∀ i, 0 < alpha i) (hbeta : ∀ i, 0 < beta i)
    (hgamma : ∀ i, 0 ≤ gamma i)
    (hsum : ∀ i, alpha i + beta i + gamma i = 1)
    (hpoint : ∀ i, inner i = alpha i • outer (left i) +
      beta i • outer (right i) + gamma i • inner (next i)) :
    affineSpan ℝ (Set.range (Sum.elim outer inner)) ≠ ⊤ := by
  intro hspan
  obtain ⟨height, hnonconstant, hzero⟩ :=
    exists_affine_height_zero_on_proper_subspace reference hne hproper
  have houterHeight : ∀ j, height (outer j) = 0 :=
    fun j => hzero (outer j) (houter j)
  have hinnerHeight : ∀ i, height (inner i) = 0 := by
    apply notch_band_heights_zero (fun j => height (outer j))
      (fun i => height (inner i)) left right next alpha beta gamma
      houterHeight halpha hbeta hgamma hsum
    intro i
    exact affine_height_of_three_point_combination height (hsum i) (hpoint i)
  obtain ⟨i, hi⟩ := exists_nonzero_affine_height_of_span_top
    (Sum.elim outer inner) hspan height hnonconstant
  cases i with
  | inl j => exact hi (houterHeight j)
  | inr i => exact hi (hinnerHeight i)

/-- The `068` flat-coefficient alternative from spatial point equations.
The reference subspace contains the pentagon vertices `0,3,4,5,8`.
The four displayed vector equations are respectively the hull inclusions
for vertices `6,5,1,8`. Full affine span supplies the nonzero height needed
by the scalar argument. The strict coefficient bounds remain explicit:
their derivation from polygon simplicity is not asserted here. -/
theorem v068_flat_alternative_of_spatial_relations
    (p : Fin 9 → E) (hspan : affineSpan ℝ (Set.range p) = ⊤)
    (reference : AffineSubspace ℝ E)
    (hne : (reference : Set E).Nonempty) (hproper : reference ≠ ⊤)
    (hplane : ∀ i ∈ ([0, 3, 4, 5, 8] : List (Fin 9)), p i ∈ reference)
    (a alpha beta ell b c d e f u k v : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hc : 0 ≤ c)
    (hd1 : d < 1) (he : 0 ≤ e)
    (hsum6 : a + alpha + beta = 1)
    (hsum5 : ell + b + c = 1)
    (hsum1 : d + e + f = 1)
    (hsum8 : u + k + v = 1)
    (hpoint6 : p 6 = a • p 1 + alpha • p 4 + beta • p 5)
    (hpoint5 : p 5 = ell • p 0 + b • p 6 + c • p 7)
    (hpoint1 : p 1 = d • p 6 + e • p 7 + f • p 8)
    (hpoint8 : p 8 = u • p 1 + k • p 2 + v • p 3) :
    c = 0 ∨ k = 0 := by
  obtain ⟨height, hnonconstant, hzero⟩ :=
    exists_affine_height_zero_on_proper_subspace reference hne hproper
  have h0 : height (p 0) = 0 := hzero _ (hplane 0 (by simp))
  have h3 : height (p 3) = 0 := hzero _ (hplane 3 (by simp))
  have h4 : height (p 4) = 0 := hzero _ (hplane 4 (by simp))
  have h5 : height (p 5) = 0 := hzero _ (hplane 5 (by simp))
  have h8 : height (p 8) = 0 := hzero _ (hplane 8 (by simp))
  have hnonzero : height (p 1) ≠ 0 ∨ height (p 6) ≠ 0 ∨
      height (p 7) ≠ 0 ∨ height (p 2) ≠ 0 := by
    obtain ⟨i, hi⟩ := exists_nonzero_affine_height_of_span_top
      p hspan height hnonconstant
    fin_cases i
    · exact False.elim (hi h0)
    · exact Or.inl hi
    · exact Or.inr (Or.inr (Or.inr hi))
    · exact False.elim (hi h3)
    · exact False.elim (hi h4)
    · exact False.elim (hi h5)
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr (Or.inl hi))
    · exact False.elim (hi h8)
  apply v068_flat_coefficient_alternative a b c d e k u
    (height (p 1)) (height (p 6)) (height (p 7)) (height (p 2))
    ha ha1 hb hc hd1 he
  · simpa only [h4, h5, mul_zero, add_zero] using
      affine_height_of_three_point_combination height hsum6 hpoint6
  · simpa only [h0, h5, mul_zero, zero_add] using
      affine_height_of_three_point_combination height hsum5 hpoint5
  · simpa only [h8, mul_zero, add_zero] using
      affine_height_of_three_point_combination height hsum1 hpoint1
  · simpa only [h8, h3, mul_zero, add_zero] using
      affine_height_of_three_point_combination height hsum8 hpoint8
  · exact hnonzero


/-- The `057` coefficient alternative from actual spatial relations. The
reference subspace contains face `F3`; the strict notch equation is the
actual containment of vertex `0` in the complementary triangle `(1,8,3)`.
Deriving that notch equation from simple polygon boundaries and the
shared-edge exclusion remains separate. -/
theorem v057_flat_alternative_of_spatial_relations
    (points : Fin 9 → E) (hspan : affineSpan ℝ (Set.range points) = ⊤)
    (reference : AffineSubspace ℝ E)
    (hne : (reference : Set E).Nonempty) (hproper : reference ≠ ⊤)
    (hplane : ∀ i ∈ ([0, 3, 4, 5] : List (Fin 9)), points i ∈ reference)
    (a alpha beta ell b c d e f p q r k u v : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hc : 0 ≤ c)
    (he : 0 ≤ e) (hf : 0 < f) (hp : 0 < p) (hq : 0 < q)
    (hsum6 : a + alpha + beta = 1) (hsum5 : ell + b + c = 1)
    (hsum1 : d + e + f = 1) (hsumnotch : p + q + r = 1)
    (hsum0 : k + u + v = 1)
    (hpoint6 : points 6 = a • points 1 + alpha • points 4 + beta • points 5)
    (hpoint5 : points 5 = ell • points 0 + b • points 6 + c • points 7)
    (hpoint1 : points 1 = d • points 6 + e • points 7 + f • points 8)
    (hnotch : points 0 = p • points 1 + q • points 8 + r • points 3)
    (hpoint0 : points 0 = k • points 2 + u • points 1 + v • points 3) :
    c = 0 ∨ k = 0 := by
  obtain ⟨height, hnonconstant, hzero⟩ :=
    exists_affine_height_zero_on_proper_subspace reference hne hproper
  have h0 : height (points 0) = 0 := hzero _ (hplane 0 (by simp))
  have h3 : height (points 3) = 0 := hzero _ (hplane 3 (by simp))
  have h4 : height (points 4) = 0 := hzero _ (hplane 4 (by simp))
  have h5 : height (points 5) = 0 := hzero _ (hplane 5 (by simp))
  have hnonzero : height (points 1) ≠ 0 ∨ height (points 6) ≠ 0 ∨
      height (points 7) ≠ 0 ∨ height (points 8) ≠ 0 ∨ height (points 2) ≠ 0 := by
    obtain ⟨i, hi⟩ := exists_nonzero_affine_height_of_span_top
      points hspan height hnonconstant
    fin_cases i
    · exact False.elim (hi h0)
    · exact Or.inl hi
    · exact Or.inr (Or.inr (Or.inr (Or.inr hi)))
    · exact False.elim (hi h3)
    · exact False.elim (hi h4)
    · exact False.elim (hi h5)
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr (Or.inl hi))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hi)))
  apply v057_flat_coefficient_alternative a b c d e f p q k u
    (height (points 1)) (height (points 6)) (height (points 7))
    (height (points 8)) (height (points 2))
    ha ha1 hb hc he hf hsum1 hp hq
  · simpa only [h4, h5, mul_zero, add_zero] using
      affine_height_of_three_point_combination height hsum6 hpoint6
  · simpa only [h0, h5, mul_zero, zero_add] using
      affine_height_of_three_point_combination height hsum5 hpoint5
  · exact affine_height_of_three_point_combination height hsum1 hpoint1
  · simpa only [h0, h3, mul_zero, add_zero] using
      affine_height_of_three_point_combination height hsumnotch hnotch
  · simpa only [h0, h3, mul_zero, add_zero] using
      affine_height_of_three_point_combination height hsum0 hpoint0
  · exact hnonzero

/-- Once the local coplanarity step puts the seven indicated vertices in
one proper affine subspace, the actual `033` hull equations force either
its face-5 flat coefficient or both face-7 flat coefficients to vanish.
Full affine span supplies the necessary nonzero height at vertex 4 or 7. -/
theorem v033_flat_alternative_of_spatial_relations
    (p : Fin 9 → E) (hspan : affineSpan ℝ (Set.range p) = ⊤)
    (reference : AffineSubspace ℝ E)
    (hne : (reference : Set E).Nonempty) (hproper : reference ≠ ⊤)
    (hplane : ∀ i ∈ ([0, 1, 2, 3, 5, 6, 8] : List (Fin 9)), p i ∈ reference)
    (alpha5 beta5 coeff5 alpha71 beta71 coeff71 alpha75 beta75 coeff75 : ℝ)
    (hsum5 : alpha5 + beta5 + coeff5 = 1)
    (hsum71 : alpha71 + beta71 + coeff71 = 1)
    (hsum75 : alpha75 + beta75 + coeff75 = 1)
    (hpoint3 : p 3 = alpha5 • p 1 + beta5 • p 2 + coeff5 • p 4)
    (hpoint1 : p 1 = alpha71 • p 6 + beta71 • p 8 + coeff71 • p 7)
    (hpoint5 : p 5 = alpha75 • p 6 + beta75 • p 8 + coeff75 • p 7) :
    coeff5 = 0 ∨ (coeff71 = 0 ∧ coeff75 = 0) := by
  obtain ⟨height, hnonconstant, hzero⟩ :=
    exists_affine_height_zero_on_proper_subspace reference hne hproper
  have h0 : height (p 0) = 0 := hzero _ (hplane 0 (by simp))
  have h1 : height (p 1) = 0 := hzero _ (hplane 1 (by simp))
  have h2 : height (p 2) = 0 := hzero _ (hplane 2 (by simp))
  have h3 : height (p 3) = 0 := hzero _ (hplane 3 (by simp))
  have h5 : height (p 5) = 0 := hzero _ (hplane 5 (by simp))
  have h6 : height (p 6) = 0 := hzero _ (hplane 6 (by simp))
  have h8 : height (p 8) = 0 := hzero _ (hplane 8 (by simp))
  have hnonzero : height (p 4) ≠ 0 ∨ height (p 7) ≠ 0 := by
    obtain ⟨i, hi⟩ := exists_nonzero_affine_height_of_span_top
      p hspan height hnonconstant
    fin_cases i
    · exact False.elim (hi h0)
    · exact False.elim (hi h1)
    · exact False.elim (hi h2)
    · exact False.elim (hi h3)
    · exact Or.inl hi
    · exact False.elim (hi h5)
    · exact False.elim (hi h6)
    · exact Or.inr hi
    · exact False.elim (hi h8)
  apply v033_flat_coefficient_alternative (height (p 4)) (height (p 7))
    coeff5 coeff71 coeff75 hnonzero
  · have h := affine_height_of_three_point_combination height hsum5 hpoint3
    simpa only [h1, h2, h3, mul_zero, zero_add] using h.symm
  · have h := affine_height_of_three_point_combination height hsum71 hpoint1
    simpa only [h1, h6, h8, mul_zero, zero_add] using h.symm
  · have h := affine_height_of_three_point_combination height hsum75 hpoint5
    simpa only [h5, h6, h8, mul_zero, zero_add] using h.symm

end Spatial

/-- Elementary data for an original face vertex in an actual triangular
hull. The last coefficient belongs to the opposite original face vertex.
The record contains concrete geometry, not an assumed support conclusion. -/
structure TriangularHullPort {g : Incidence} (geom : FaceGeometry g)
    (coefficient : ℝ) where
  face : Fin g.faces.length
  port : Nat
  opposite : Nat
  sideStart : Plane
  sideEnd : Plane
  alpha : ℝ
  beta : ℝ
  alpha_nonneg : 0 ≤ alpha
  beta_nonneg : 0 ≤ beta
  sum_one : alpha + beta + coefficient = 1
  area_ne_zero : planarArea sideStart sideEnd (geom.vertex face opposite) ≠ 0
  point_eq : geom.vertex face port = alpha • sideStart + beta • sideEnd +
    coefficient • geom.vertex face opposite
  region_subset : geom.region face ⊆ convexHull ℝ
    ({sideStart, sideEnd, geom.vertex face opposite} : Set Plane)

/-- A vanished hull coefficient gives the actual supporting direction used
by the rigid-placement theorem, with no redefinition of the intact face. -/
theorem TriangularHullPort.support_of_zero {g : Incidence}
    {geom : FaceGeometry g} {coefficient : ℝ}
    (port : TriangularHullPort geom coefficient) (hz : coefficient = 0) :
    GeometricSupportPair geom port.face port.port port.opposite := by
  obtain ⟨L, hL, _, hbounds⟩ := exists_weak_support_of_zero_hull_coefficient
    port.area_ne_zero port.alpha_nonneg port.beta_nonneg hz
    port.sum_one port.point_eq
  exact geometricSupportPair_of_functional geom port.face port.port port.opposite L hL
    (fun x hx => (hbounds x (port.region_subset hx)).1)
    (fun x hx => (hbounds x (port.region_subset hx)).2)

/-- When the side and the port lie in a zero plane but the opposite vertex
does not, the actual barycentric relation forces its opposite coefficient
to vanish. This applies to an affine height pulled back through a face chart. -/
theorem TriangularHullPort.coefficient_eq_zero_of_height {g : Incidence}
    {geom : FaceGeometry g} {coefficient : ℝ}
    (port : TriangularHullPort geom coefficient) (height : Plane →ᵃ[ℝ] ℝ)
    (hstart : height port.sideStart = 0) (hend : height port.sideEnd = 0)
    (hport : height (geom.vertex port.face port.port) = 0)
    (hopposite : height (geom.vertex port.face port.opposite) ≠ 0) :
    coefficient = 0 := by
  have h := affine_height_of_three_point_combination height port.sum_one port.point_eq
  have hproduct : coefficient * height (geom.vertex port.face port.opposite) = 0 := by
    simpa only [hstart, hend, hport, mul_zero, zero_add] using h.symm
  exact (mul_eq_zero.mp hproduct).resolve_right hopposite

/-- A supporting-plane section therefore supplies the actual additional
support pair on the intact face. No flat-angle convention is required. -/
theorem TriangularHullPort.support_of_height {g : Incidence}
    {geom : FaceGeometry g} {coefficient : ℝ}
    (port : TriangularHullPort geom coefficient) (height : Plane →ᵃ[ℝ] ℝ)
    (hstart : height port.sideStart = 0) (hend : height port.sideEnd = 0)
    (hport : height (geom.vertex port.face port.port) = 0)
    (hopposite : height (geom.vertex port.face port.opposite) ≠ 0) :
    GeometricSupportPair geom port.face port.port port.opposite :=
  port.support_of_zero
    (port.coefficient_eq_zero_of_height height hstart hend hport hopposite)

/-- The original labels of an additional port, sorted as in the finite
certificate. The supporting direction can always be reversed. -/
def TriangularHullPort.step {g : Incidence} {geom : FaceGeometry g}
    {coefficient : ℝ} (port : TriangularHullPort geom coefficient) : Step :=
  ⟨port.face.val, (orderedPair port.port port.opposite).1,
    (orderedPair port.port port.opposite).2⟩

/-- Match a vanishing actual hull coefficient to an actual stored completion
record. The face bound and geometric support premise are constructed. -/
theorem supported_alternative_of_zero_port {g : Incidence}
    {geom : FaceGeometry g} {coefficient : ℝ}
    (port : TriangularHullPort geom coefficient) (hz : coefficient = 0)
    (ws : List Alternative) (hmem : ∃ w ∈ ws, w.extra = port.step) :
    ∃ w ∈ ws, ∃ hf : w.extra.face < g.faces.length,
      GeometricSupportPair geom ⟨w.extra.face, hf⟩ w.extra.entry w.extra.exit := by
  obtain ⟨w, hw, heq⟩ := hmem
  have hf : w.extra.face < g.faces.length := by
    simpa only [heq, TriangularHullPort.step] using port.face.isLt
  refine ⟨w, hw, hf, ?_⟩
  simpa only [heq, TriangularHullPort.step] using (port.support_of_zero hz).ordered

/-- A scalar disjunction now yields a disjunction of real supporting pairs.
The two ports can belong to different original faces. -/
theorem support_alternative_of_flat_coefficients {g : Incidence}
    {geom : FaceGeometry g} {c k : ℝ}
    (first : TriangularHullPort geom c) (second : TriangularHullPort geom k)
    (hflat : c = 0 ∨ k = 0) :
    GeometricSupportPair geom first.face first.port first.opposite ∨
      GeometricSupportPair geom second.face second.port second.opposite := by
  rcases hflat with h | h
  · exact Or.inl (first.support_of_zero h)
  · exact Or.inr (second.support_of_zero h)

/-- The stronger `033` scalar conclusion supplies one weak pair, or both
weak pairs on its other triangular-hull face. -/
theorem support_alternative_of_three_flat_coefficients {g : Incidence}
    {geom : FaceGeometry g} {c a b : ℝ}
    (first : TriangularHullPort geom c) (second : TriangularHullPort geom a)
    (third : TriangularHullPort geom b) (hflat : c = 0 ∨ (a = 0 ∧ b = 0)) :
    GeometricSupportPair geom first.face first.port first.opposite ∨
      (GeometricSupportPair geom second.face second.port second.opposite ∧
       GeometricSupportPair geom third.face third.port third.opposite) := by
  rcases hflat with h | ⟨ha, hb⟩
  · exact Or.inl (first.support_of_zero h)
  · exact Or.inr ⟨second.support_of_zero ha, third.support_of_zero hb⟩

/-- The augmented table selects the old model with precisely one additional
pair in the indicated face; the new assignment always chooses its singleton
model. This identity uses the actual finite table definition. -/
theorem selectedModel_augmentTable (table : List (List Model)) (a : Assignment)
    (extra : Step) (f : Nat) (hf : f < table.length) :
    selectedModel (augmentTable table a extra) (List.replicate table.length 0) f =
      if f = extra.face then
        { selectedModel table a f with
          pairs := orderedPair extra.entry extra.exit :: (selectedModel table a f).pairs }
      else selectedModel table a f := by
  simp [selectedModel, augmentTable, List.getD_eq_getElem?_getD, hf]

/-- A genuine support pair can be added to the finite model table without
losing the support interpretation of any other stored pair. -/
theorem modelsGeometricallySupported_augmentTable
    {g : Incidence} (geom : FaceGeometry g)
    (table : List (List Model)) (a : Assignment) (extra : Step)
    (hlen : table.length = g.faces.length)
    (hm : ModelsGeometricallySupported geom table a)
    (hf : extra.face < g.faces.length)
    (hextra : GeometricSupportPair geom ⟨extra.face, hf⟩ extra.entry extra.exit) :
    ModelsGeometricallySupported geom (augmentTable table a extra)
      (List.replicate table.length 0) := by
  intro f p hp
  have hftable : f.val < table.length := by simpa only [hlen] using f.isLt
  rw [selectedModel_augmentTable table a extra f.val hftable] at hp
  by_cases heq : f.val = extra.face
  · simp only [if_pos heq] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · have hface : f = (⟨extra.face, hf⟩ : Fin g.faces.length) := Fin.ext heq
      simpa only [hface] using hextra.ordered
    · exact hm f p hp
  · simp only [if_neg heq] at hp
    exact hm f p hp

/-- Select a geometrically available extra pair from the actual checked
completion witnesses. The resulting maps preserve every face metric, have
disjoint interiors and matching original hinge labels, form a connected
union, and retain the checked local noninterlacing property.

The extra-pair existence hypothesis is deliberately geometric. The finite
checker proves that each candidate would suffice, not that one is available.
`support_alternative_of_flat_coefficients` supplies such alternatives once
the appropriate actual hull data and spatial equations have been derived. -/
theorem alternative_trails_connected_rigid_placement
    {g : Incidence} {rotations : VertexRotations}
    (table : List (List Model)) (a : Assignment) (ws : List Alternative)
    (hw : HasAlternativeTrailsWith
      (fun t => IsRotationSystem g rotations ∧ NoninterlacingTrail rotations t)
      g table a ws)
    (geom : FaceGeometry g) (hlen : table.length = g.faces.length)
    (hm : ModelsGeometricallySupported geom table a)
    (hn : 0 < g.faces.length) (hc : ∀ f, IsConnected (geom.region f))
    (hextra : ∃ w ∈ ws, ∃ hf : w.extra.face < g.faces.length,
      GeometricSupportPair geom ⟨w.extra.face, hf⟩ w.extra.entry w.extra.exit) :
    ∃ w ∈ ws, ∃ ht : IsSupportTrail g (augmentTable table a w.extra)
        (List.replicate table.length 0) w.trail,
      ∃ place : Fin w.trail.length → Plane → Plane,
        IsRotationSystem g rotations ∧ NoninterlacingTrail rotations w.trail ∧
        IsRigidTrailPlacement ht geom place ∧
        IsConnected (⋃ i, place i '' geom.region (trailFace ht i)) := by
  obtain ⟨w, hwmem, hf, hpair⟩ := hextra
  obtain ⟨hvalid, hrot, hnc⟩ := hw.2 w hwmem
  have ht := hvalid.2.2.2.2
  have hm' := modelsGeometricallySupported_augmentTable
    geom table a w.extra hlen hm hf hpair
  obtain ⟨place, hp, hconnected⟩ :=
    supportTrail_connected_rigid_placement ht geom hm' hn hc
  exact ⟨w, hwmem, ht, place, hrot, hnc, hp, hconnected⟩


/-- End-to-end completion from a two-coefficient alternative and matching
stored extra-pair labels. The actual geometric pair, its orientation, the
augmented model semantics, and the connected rigid placement are all
constructed. This can be fed by `v068_flat_alternative_of_spatial_relations`
or by the `057` theorem once its strict notch equation is available. -/
theorem flat_alternatives_connected_rigid_placement
    {g : Incidence} {rotations : VertexRotations}
    (table : List (List Model)) (a : Assignment) (ws : List Alternative)
    (hw : HasAlternativeTrailsWith
      (fun t => IsRotationSystem g rotations ∧ NoninterlacingTrail rotations t)
      g table a ws)
    (geom : FaceGeometry g) (hlen : table.length = g.faces.length)
    (hm : ModelsGeometricallySupported geom table a)
    (hn : 0 < g.faces.length) (hc : ∀ f, IsConnected (geom.region f))
    {c k : ℝ} (first : TriangularHullPort geom c) (second : TriangularHullPort geom k)
    (hfirst : ∃ w ∈ ws, w.extra = first.step)
    (hsecond : ∃ w ∈ ws, w.extra = second.step)
    (hflat : c = 0 ∨ k = 0) :
    ∃ w ∈ ws, ∃ ht : IsSupportTrail g (augmentTable table a w.extra)
        (List.replicate table.length 0) w.trail,
      ∃ place : Fin w.trail.length → Plane → Plane,
        IsRotationSystem g rotations ∧ NoninterlacingTrail rotations w.trail ∧
        IsRigidTrailPlacement ht geom place ∧
        IsConnected (⋃ i, place i '' geom.region (trailFace ht i)) := by
  apply alternative_trails_connected_rigid_placement table a ws hw geom hlen hm hn hc
  rcases hflat with h | h
  · exact supported_alternative_of_zero_port first h ws hfirst
  · exact supported_alternative_of_zero_port second h ws hsecond

end Ununfoldability.Vertex.Minima

end
