module

public import Ununfoldability.Vertex.Minima.ResidualRealization
public import Ununfoldability.Vertex.PolygonBoundary
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

noncomputable section

/-!
# Strict barycentric coefficients from actual boundary-edge avoidance

An original polygon vertex cannot lie on a nonincident boundary edge of a
simple polygon. When two sides of an actual triangular hull are such edges,
this fact gives the two strict barycentric coefficients used by the residual
proofs. The coefficients are extracted from convex-hull membership; they are
not additional assumptions on a realization. Flat points on the remaining
hull side remain allowed.

The statements below concern points and segments. A separate polygonal
boundary model supplies their nonincident-edge hypotheses. Uncompiled draft.
-/

namespace Ununfoldability.Vertex.Minima

open Set
open scoped BigOperators

section VectorSpace

variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]

/-- Extract all three nonnegative coefficients from actual triangle hull
membership. Distinct vertices keep the finite-set sum in the stated order. -/
theorem exists_triangle_coefficients {a b c x : E}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hx : x ∈ convexHull ℝ ({a, b, c} : Set E)) :
    ∃ alpha beta gamma : ℝ, 0 ≤ alpha ∧ 0 ≤ beta ∧ 0 ≤ gamma ∧
      alpha + beta + gamma = 1 ∧ x = alpha • a + beta • b + gamma • c := by
  classical
  have hx' : x ∈ convexHull ℝ (({a, b, c} : Finset E) : Set E) := by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using hx
  obtain ⟨w, hwpos, hwsum, hpoint⟩ := Finset.mem_convexHull'.mp hx'
  refine ⟨w a, w b, w c, hwpos a (by simp), hwpos b (by simp),
    hwpos c (by simp), ?_, ?_⟩
  · simpa [hab, hac, hbc, add_assoc] using hwsum
  · simpa [hab, hac, hbc, add_assoc] using hpoint.symm

/-- Avoiding the other two hull sides makes the coefficients at the
bracketing endpoints strictly positive. The opposite coefficient may be
zero, exactly as required for the flat residual alternatives. -/
theorem exists_strict_bracketing_coefficients {a b c x : E}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hx : x ∈ convexHull ℝ ({a, b, c} : Set E))
    (hnotac : x ∉ segment ℝ a c) (hnotbc : x ∉ segment ℝ b c) :
    ∃ alpha beta gamma : ℝ, 0 < alpha ∧ 0 < beta ∧ 0 ≤ gamma ∧
      alpha + beta + gamma = 1 ∧ x = alpha • a + beta • b + gamma • c := by
  obtain ⟨alpha, beta, gamma, ha, hb, hc, hsum, hpoint⟩ :=
    exists_triangle_coefficients hab hac hbc hx
  have ha0 : alpha ≠ 0 := by
    intro hz
    apply hnotbc
    refine ⟨beta, gamma, hb, hc, ?_, ?_⟩
    · simpa only [hz, zero_add] using hsum
    · simpa only [hz, zero_smul, zero_add] using hpoint.symm
  have hb0 : beta ≠ 0 := by
    intro hz
    apply hnotac
    refine ⟨alpha, gamma, ha, hc, ?_, ?_⟩
    · simpa only [hz, add_zero] using hsum
    · simpa only [hz, zero_smul, add_zero] using hpoint.symm
  exact ⟨alpha, beta, gamma, lt_of_le_of_ne ha (Ne.symm ha0),
    lt_of_le_of_ne hb (Ne.symm hb0), hc, hsum, hpoint⟩

/-- Affine face charts preserve the actual three-point equation. This
allows the strict planar coefficients to be used by the spatial residual
proofs without assuming new spatial equations. -/
theorem affine_map_of_three_point_combination (chart : E →ᵃ[ℝ] F)
    {a b c x : E} {alpha beta gamma : ℝ}
    (hsum : alpha + beta + gamma = 1)
    (hpoint : x = alpha • a + beta • b + gamma • c) :
    chart x = alpha • chart a + beta • chart b + gamma • chart c := by
  let points : Fin 3 → E := ![a, b, c]
  let weights : Fin 3 → ℝ := ![alpha, beta, gamma]
  have hw : ∑ i : Fin 3, weights i = 1 := by
    simpa [weights, Fin.sum_univ_succ, add_assoc] using hsum
  have hx : x = ∑ i : Fin 3, weights i • points i := by
    simpa [points, weights, Fin.sum_univ_succ, add_assoc] using hpoint
  rw [hx, ← Finset.affineCombination_eq_linear_combination Finset.univ points weights hw,
    Finset.map_affineCombination Finset.univ points weights hw chart,
    Finset.affineCombination_eq_linear_combination Finset.univ (chart ∘ points) weights hw]
  simp [points, weights, Fin.sum_univ_succ, add_assoc]

end VectorSpace

/-- The elementary boundary nonintersection property used here. Each
original vertex avoids every original boundary edge not incident to it.
This is independent of hull models, coefficient choices, and unfolding. -/
def VertexAvoidsNonincidentEdges {g : Incidence} (geom : FaceGeometry g) : Prop :=
  ∀ f : Fin g.faces.length, ∀ v u w : Nat,
    v ∈ g.faces.getD f.val [] →
    boundaryEdge (g.faces.getD f.val []) u w = true →
    v ≠ u → v ≠ w →
    geom.vertex f v ∉ segment ℝ (geom.vertex f u) (geom.vertex f w)

/-- The coefficient-extraction interface follows from the original simple
polygonal boundaries. It is not an extra realization axiom. -/
theorem vertexAvoidsNonincidentEdges_of_simple_boundary
    {g : Incidence} (geom : FaceGeometry g)
    (hboundary : ∀ f : Fin g.faces.length,
      SimplePolygonBoundary (g.faces.getD f.val []) (geom.vertex f)) :
    VertexAvoidsNonincidentEdges geom := by
  intro f v u w hv hedge hvu hvw
  exact (hboundary f).vertex_not_mem_boundary_segment v u w hv hedge hvu hvw

private theorem planarArea_zero_on_affineSpan {s : Set Plane} {a b x : Plane}
    (hz : ∀ c ∈ s, planarArea a b c = 0) (hx : x ∈ affineSpan ℝ s) :
    planarArea a b x = 0 := by
  refine affineSpan_induction (p := fun z => planarArea a b z = 0) hx hz ?_
  intro r u v w hu hv hw
  change planarArea a b (r • (u - v) + w) = 0
  have he : planarArea a b (r • (u - v) + w) =
      r * (planarArea a b u - planarArea a b v) + planarArea a b w := by
    dsimp [planarArea]
    ring
  rw [he, hu, hv, hw]
  ring

/-- Actual geometric hull data for one intact face. Its three original
labels occur on the face, its hull triangle is nondegenerate, and it
contains the entire region. No support or rejection conclusion is a field. -/
structure FaceTriangleHull {g : Incidence} (geom : FaceGeometry g)
    (f : Fin g.faces.length) (a b c : Nat) : Prop where
  a_mem : a ∈ g.faces.getD f.val []
  b_mem : b ∈ g.faces.getD f.val []
  c_mem : c ∈ g.faces.getD f.val []
  area_ne_zero : planarArea (geom.vertex f a) (geom.vertex f b) (geom.vertex f c) ≠ 0
  region_subset : geom.region f ⊆ convexHull ℝ
    ({geom.vertex f a, geom.vertex f b, geom.vertex f c} : Set Plane)

/-- Nonempty interior of the intact face makes a containing triangle
nondegenerate. Thus callers with simple original labels need only provide
the actual triangle containment, not a separate signed-area premise. -/
theorem faceTriangleHull_of_containment
    {g : Incidence} (geom : FaceGeometry g) (f : Fin g.faces.length)
    (hboundary : SimplePolygonBoundary (g.faces.getD f.val []) (geom.vertex f))
    (a b c : Nat) (ha : a ∈ g.faces.getD f.val [])
    (hb : b ∈ g.faces.getD f.val []) (hc : c ∈ g.faces.getD f.val [])
    (hab : a ≠ b)
    (hface : geom.region f ⊆ convexHull ℝ
      ({geom.vertex f a, geom.vertex f b, geom.vertex f c} : Set Plane)) :
    FaceTriangleHull geom f a b c := by
  refine ⟨ha, hb, hc, ?_, hface⟩
  have hfull : affineSpan ℝ
      ({geom.vertex f a, geom.vertex f b, geom.vertex f c} : Set Plane) = ⊤ :=
    affineSpan_eq_top_of_nonempty_interior
      ((geom.interior_nonempty f).mono (interior_mono hface))
  have hab' : geom.vertex f a ≠ geom.vertex f b := fun heq =>
    hab (hboundary.vertex_inj (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb) heq)
  intro hz
  have hvertices : ∀ p ∈ ({geom.vertex f a, geom.vertex f b, geom.vertex f c} : Set Plane),
      planarArea (geom.vertex f a) (geom.vertex f b) p = 0 := by
    intro p hp
    rcases hp with rfl | rfl | rfl
    · unfold planarArea; ring
    · unfold planarArea; ring
    · exact hz
  have hall (p : Plane) : planarArea (geom.vertex f a) (geom.vertex f b) p = 0 :=
    planarArea_zero_on_affineSpan hvertices (by rw [hfull]; trivial)
  have hx := hall ((geom.vertex f a).1 + 1, (geom.vertex f a).2)
  have hy := hall ((geom.vertex f a).1, (geom.vertex f a).2 + 1)
  apply hab'
  apply Prod.ext
  · dsimp [planarArea] at hy
    nlinarith
  · dsimp [planarArea] at hx
    nlinarith

/-- Every pair of the three actual hull vertices supports the intact face.
The proof constructs the functionals from the geometric triangle. -/
theorem FaceTriangleHull.pairs_supported {g : Incidence} {geom : FaceGeometry g}
    {f : Fin g.faces.length} {a b c : Nat} (h : FaceTriangleHull geom f a b c) :
    ∀ p ∈ allPairs [a, b, c], GeometricSupportPair geom f p.1 p.2 := by
  obtain ⟨hab, hbc, hca⟩ := triangle_all_three_strict_support_pairs h.area_ne_zero
  have hab' := geometricSupportPair_of_strictAntipodal geom f a b _ h.region_subset hab
  have hbc' := geometricSupportPair_of_strictAntipodal geom f b c _ h.region_subset hbc
  have hca' := geometricSupportPair_of_strictAntipodal geom f c a _ h.region_subset hca
  intro p hp
  have hcases : p = orderedPair a b ∨ p = orderedPair a c ∨ p = orderedPair b c := by
    simpa [allPairs, choose] using hp
  rcases hcases with rfl | rfl | rfl
  · exact hab'.ordered
  · exact hca'.symm.ordered
  · exact hbc'.ordered

/-- Actual triangle containment gives the entire selected model semantics
once the remaining hypotheses have been checked on its finite labels. -/
theorem FaceTriangleHull.model_realized {g : Incidence} {geom : FaceGeometry g}
    {f : Fin g.faces.length} {a b c : Nat} (h : FaceTriangleHull geom f a b c)
    (m : Model) (hhull : m.hull.toFinset = {a, b, c})
    (hpairs : m.pairs ⊆ allPairs [a, b, c])
    (homitted : ∀ v ∈ m.omitted, v ∈ g.faces.getD f.val [] ∧ v ∉ m.hull) :
    FaceModelRealized geom f m := by
  classical
  refine ⟨fun p hp => h.pairs_supported p (hpairs hp), ?_, ?_⟩
  · intro v hv
    have hv' : v ∈ ({a, b, c} : Finset Nat) := by
      rw [← hhull]
      exact List.mem_toFinset.mpr hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
    rcases hv' with rfl | rfl | rfl
    · exact h.a_mem
    · exact h.b_mem
    · exact h.c_mem
  · intro v hv
    obtain ⟨hvcycle, hvnot⟩ := homitted v hv
    refine ⟨hvcycle, hvnot, ?_⟩
    simpa only [hhull, Finset.coe_insert, Finset.coe_singleton,
      Set.image_insert_eq, Set.image_singleton] using
      h.region_subset (geom.vertex_mem f v hvcycle)

/-- Every original vertex of the face has nonnegative barycentric
coefficients in its actual triangle hull. -/
theorem FaceTriangleHull.exists_coefficients
    {g : Incidence} {geom : FaceGeometry g}
    {f : Fin g.faces.length} {a b c v : Nat} (h : FaceTriangleHull geom f a b c)
    (hv : v ∈ g.faces.getD f.val []) :
    ∃ alpha beta gamma : ℝ, 0 ≤ alpha ∧ 0 ≤ beta ∧ 0 ≤ gamma ∧
      alpha + beta + gamma = 1 ∧ geom.vertex f v =
        alpha • geom.vertex f a + beta • geom.vertex f b + gamma • geom.vertex f c := by
  apply exists_triangle_coefficients
    (a := geom.vertex f a) (b := geom.vertex f b) (c := geom.vertex f c)
  · intro heq
    exact h.area_ne_zero (by rw [heq]; unfold planarArea; ring)
  · intro heq
    exact h.area_ne_zero (by rw [heq]; unfold planarArea; ring)
  · intro heq
    exact h.area_ne_zero (by rw [heq]; unfold planarArea; ring)
  · exact h.region_subset (geom.vertex_mem f v hv)

/-- An omitted original vertex bracketed by `a,b` acquires its strict
coefficients from the two other original boundary edges `a--c,b--c`.
The boundary nonintersection property is the sole simplicity input. -/
theorem FaceTriangleHull.exists_strict_coefficients
    {g : Incidence} {geom : FaceGeometry g}
    {f : Fin g.faces.length} {a b c v : Nat} (h : FaceTriangleHull geom f a b c)
    (havoid : VertexAvoidsNonincidentEdges geom)
    (hv : v ∈ g.faces.getD f.val [])
    (hac : boundaryEdge (g.faces.getD f.val []) a c = true)
    (hbc : boundaryEdge (g.faces.getD f.val []) b c = true)
    (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c) :
    ∃ alpha beta gamma : ℝ, 0 < alpha ∧ 0 < beta ∧ 0 ≤ gamma ∧
      alpha + beta + gamma = 1 ∧ geom.vertex f v =
        alpha • geom.vertex f a + beta • geom.vertex f b + gamma • geom.vertex f c := by
  have hab' : geom.vertex f a ≠ geom.vertex f b := by
    intro heq
    apply h.area_ne_zero
    simp [heq, planarArea]
  have hac' : geom.vertex f a ≠ geom.vertex f c := by
    intro heq
    apply h.area_ne_zero
    simp [heq, planarArea]
  have hbc' : geom.vertex f b ≠ geom.vertex f c := by
    intro heq
    apply h.area_ne_zero
    rw [heq]
    unfold planarArea
    ring
  exact exists_strict_bracketing_coefficients hab' hac' hbc'
    (h.region_subset (geom.vertex_mem f v hv))
    (havoid f v a c hv hac hva hvc) (havoid f v b c hv hbc hvb hvc)

/-- Transfer an actual face point's triangle membership into spatial
coordinates using the face's affine chart. -/
theorem FaceTriangleHull.spatial_mem {g : Incidence} {geom : FaceGeometry g}
    {f : Fin g.faces.length} {a b c v : Nat} (h : FaceTriangleHull geom f a b c)
    (point : Nat → Space) (chart : Plane →ᵃ[ℝ] Space)
    (hchart : ∀ w ∈ g.faces.getD f.val [], chart (geom.vertex f w) = point w)
    (hv : v ∈ g.faces.getD f.val []) :
    point v ∈ convexHull ℝ ({point a, point b, point c} : Set Space) := by
  have hmem := Set.mem_image_of_mem chart (h.region_subset (geom.vertex_mem f v hv))
  rw [chart.image_convexHull] at hmem
  simpa only [Set.image_insert_eq, Set.image_singleton, hchart v hv,
    hchart a h.a_mem, hchart b h.b_mem, hchart c h.c_mem] using hmem

/-- Transfer one extracted barycentric equation through the actual affine
face chart. All four chart equalities concern original face labels. -/
theorem FaceTriangleHull.spatial_equation {g : Incidence} {geom : FaceGeometry g}
    {f : Fin g.faces.length} {a b c v : Nat} (h : FaceTriangleHull geom f a b c)
    (point : Nat → Space) (chart : Plane →ᵃ[ℝ] Space)
    (hchart : ∀ w ∈ g.faces.getD f.val [], chart (geom.vertex f w) = point w)
    (hv : v ∈ g.faces.getD f.val []) {alpha beta gamma : ℝ}
    (hsum : alpha + beta + gamma = 1)
    (hpoint : geom.vertex f v = alpha • geom.vertex f a +
      beta • geom.vertex f b + gamma • geom.vertex f c) :
    point v = alpha • point a + beta • point b + gamma • point c := by
  have heq := affine_map_of_three_point_combination chart hsum hpoint
  simpa only [hchart v hv, hchart a h.a_mem, hchart b h.b_mem,
    hchart c h.c_mem] using heq

/-- The three actual hull points are affinely independent. Their entire
triangle contains a nonempty planar interior, so its span has dimension two. -/
theorem FaceTriangleHull.affineIndependent
    {g : Incidence} {geom : FaceGeometry g}
    {f : Fin g.faces.length} {a b c : Nat} (h : FaceTriangleHull geom f a b c) :
    AffineIndependent ℝ (![geom.vertex f a, geom.vertex f b, geom.vertex f c] : Fin 3 → Plane) := by
  apply affineIndependent_iff_not_collinear_set.mpr
  intro hcollinear
  have hfull : affineSpan ℝ
      ({geom.vertex f a, geom.vertex f b, geom.vertex f c} : Set Plane) = ⊤ :=
    affineSpan_eq_top_of_nonempty_interior
      ((geom.interior_nonempty f).mono (interior_mono h.region_subset))
  have hdim := collinear_iff_finrank_le_one.mp hcollinear
  rw [← direction_affineSpan, hfull, AffineSubspace.direction_top] at hdim
  norm_num [Plane] at hdim

/-- An injective actual spatial face chart preserves the nondegenerate
triangle, providing uniqueness of its affine coordinates in space. -/
theorem FaceTriangleHull.spatial_affineIndependent
    {g : Incidence} {geom : FaceGeometry g}
    {f : Fin g.faces.length} {a b c : Nat} (h : FaceTriangleHull geom f a b c)
    (point : Nat → Space) (chart : Plane →ᵃ[ℝ] Space)
    (hinjective : Function.Injective chart)
    (hchart : ∀ v ∈ g.faces.getD f.val [], chart (geom.vertex f v) = point v) :
    AffineIndependent ℝ (![point a, point b, point c] : Fin 3 → Space) := by
  have hind := h.affineIndependent.map' chart hinjective
  have hpoints : chart ∘ (![geom.vertex f a, geom.vertex f b, geom.vertex f c] : Fin 3 → Plane) =
      (![point a, point b, point c] : Fin 3 → Space) := by
    funext i
    fin_cases i
    · exact hchart a h.a_mem
    · exact hchart b h.b_mem
    · exact hchart c h.c_mem
  simpa only [hpoints] using hind

/-- A locally extracted coefficient that vanishes produces the weak pair
on the intact original face. The port record is assembled here. -/
theorem FaceTriangleHull.support_of_local_combination
    {g : Incidence} {geom : FaceGeometry g}
    {f : Fin g.faces.length} {a b c v : Nat} (h : FaceTriangleHull geom f a b c)
    {alpha beta gamma : ℝ} (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hsum : alpha + beta + gamma = 1)
    (hpoint : geom.vertex f v = alpha • geom.vertex f a +
      beta • geom.vertex f b + gamma • geom.vertex f c)
    (hzero : gamma = 0) : GeometricSupportPair geom f v c := by
  let port : TriangularHullPort geom gamma := {
    face := f
    port := v
    opposite := c
    sideStart := geom.vertex f a
    sideEnd := geom.vertex f b
    alpha := alpha
    beta := beta
    alpha_nonneg := halpha
    beta_nonneg := hbeta
    sum_one := hsum
    area_ne_zero := h.area_ne_zero
    point_eq := hpoint
    region_subset := h.region_subset }
  exact port.support_of_zero hzero

/-- A global supporting plane through an omitted face vertex forces its
coefficient at a positive-height hull vertex to vanish. This derives a
weak pair even before the heights of the other two hull vertices are known
to vanish. -/
theorem FaceTriangleHull.support_of_spatial_height
    {g : Incidence} {geom : FaceGeometry g}
    {f : Fin g.faces.length} {a b c v : Nat} (h : FaceTriangleHull geom f a b c)
    (point : Nat → Space) (chart : Plane →ᵃ[ℝ] Space)
    (hchart : ∀ w ∈ g.faces.getD f.val [], chart (geom.vertex f w) = point w)
    (hv : v ∈ g.faces.getD f.val [])
    (height : Space →ᵃ[ℝ] ℝ)
    (ha : 0 ≤ height (point a)) (hb : 0 ≤ height (point b))
    (hc : 0 < height (point c)) (hzero : height (point v) = 0) :
    GeometricSupportPair geom f v c := by
  obtain ⟨alpha, beta, gamma, halpha, hbeta, hgamma, hsum, hlocal⟩ :=
    h.exists_coefficients hv
  have hspatial := h.spatial_equation point chart hchart hv hsum hlocal
  have hheight := affine_height_of_three_point_combination height hsum hspatial
  have hproducta := mul_nonneg halpha ha
  have hproductb := mul_nonneg hbeta hb
  have hproductc := mul_nonneg hgamma hc.le
  have hcoefficient : gamma = 0 := by
    have hproduct : gamma * height (point c) = 0 := by
      rw [hzero] at hheight
      linarith
    exact (mul_eq_zero.mp hproduct).resolve_right (ne_of_gt hc)
  let port : TriangularHullPort geom gamma := {
    face := f
    port := v
    opposite := c
    sideStart := geom.vertex f a
    sideEnd := geom.vertex f b
    alpha := alpha
    beta := beta
    alpha_nonneg := halpha
    beta_nonneg := hbeta
    sum_one := hsum
    area_ne_zero := h.area_ne_zero
    point_eq := hlocal
    region_subset := h.region_subset }
  exact port.support_of_zero hcoefficient

/-- Three spatial points never affinely span three-dimensional space. The
reference plane needed by a triangular-hull face is therefore proper,
without requiring a separate height or properness assumption. -/
theorem affineSpan_triangle_space_ne_top (a b c : Space) :
    affineSpan ℝ ({a, b, c} : Set Space) ≠ ⊤ := by
  have h := affineSpan_range_ne_top_of_card_le_finrank ℝ
    (ι := Fin 3) (V := Space) (P := Space) (by simp [Space])
    (![a, b, c] : Fin 3 → Space)
  have hrange : Set.range (![a, b, c] : Fin 3 → Space) =
      ({a, b, c} : Set Space) := by
    ext x
    simp [or_comm, or_left_comm]
  simpa only [hrange] using h

end Ununfoldability.Vertex.Minima

end
