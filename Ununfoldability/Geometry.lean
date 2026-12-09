module

public import Ununfoldability.Definitions

@[expose] public section

/-!
# Euclidean meaning of the coordinate certificate

These lemmas are independent of the finite list of tree certificates. They
connect the determinant tests to positive barycentric coordinates, account for
the positive vertical rescaling, and prove uniqueness of a triangle from two
fixed vertices, its lengths, and its side of the common edge.

This source is an uncompiled proof draft. No elaboration or kernel check has
been performed. The proofs contain no admitted statements or custom axioms.
-/

namespace Ununfoldability.EuclideanBridge

/-- Strictly positive barycentric coordinates in a triangle. The order of the
vertices is immaterial to this geometric definition. -/
def BarycentricInterior (a b c x : Point) : Prop :=
  ∃ u v w : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u + v + w = 1 ∧
    x = (u * a.1 + v * b.1 + w * c.1,
         u * a.2 + v * b.2 + w * c.2)

/-- The closed geometric triangle, expressed as its convex combinations. -/
def closedTriangle (a b c : Point) : Set Point :=
  {x | ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧
    x = (u * a.1 + v * b.1 + w * c.1,
         u * a.2 + v * b.2 + w * c.2)}

private theorem area_sum (a b c x : Point) :
    orient b c x + orient c a x + orient a b x = orient a b c := by
  dsimp [orient]
  ring

private theorem area_barycentric_x (a b c x : Point) :
    orient b c x * a.1 + orient c a x * b.1 + orient a b x * c.1 =
      orient a b c * x.1 := by
  dsimp [orient]
  ring

private theorem area_barycentric_y (a b c x : Point) :
    orient b c x * a.2 + orient c a x * b.2 + orient a b x * c.2 =
      orient a b c * x.2 := by
  dsimp [orient]
  ring

/-- Three positive side tests describe actual positive barycentric coordinates;
no overlap fact is included in the hypotheses. -/
theorem barycentricInterior_of_positive_sides {a b c x : Point}
    (hab : 0 < orient a b x) (hbc : 0 < orient b c x)
    (hca : 0 < orient c a x) : BarycentricInterior a b c x := by
  have hD : 0 < orient a b c := by
    have hsum := area_sum a b c x
    linarith
  have hD0 : orient a b c ≠ 0 := ne_of_gt hD
  refine ⟨orient b c x / orient a b c,
    orient c a x / orient a b c, orient a b x / orient a b c,
    div_pos hbc hD, div_pos hca hD, div_pos hab hD, ?_, ?_⟩
  · rw [← add_div, ← add_div, area_sum, div_self hD0]
  · apply Prod.ext
    · change x.1 = _
      field_simp [hD0]
      nlinarith [area_barycentric_x a b c x]
    · change x.2 = _
      field_simp [hD0]
      nlinarith [area_barycentric_y a b c x]

private theorem barycentric_swap {a b c x : Point}
    (h : BarycentricInterior a c b x) : BarycentricInterior a b c x := by
  rcases h with ⟨u, w, v, hu, hw, hv, hsum, hx⟩
  refine ⟨u, v, w, hu, hv, hw, ?_, ?_⟩
  · linarith
  · rw [hx]
    apply Prod.ext <;> simp only [Prod.mk.injEq] <;> ring

/-- The certificate's signed side test has its usual geometric barycentric
meaning for either orientation. In particular, it cannot designate a point
outside the triangle. -/
theorem strictTriangle_barycentric {a b c x : Point}
    (h : strictTriangle a b c x) : BarycentricInterior a b c x := by
  rcases h with h | h
  · exact barycentricInterior_of_positive_sides h.1 h.2.1 h.2.2
  · apply barycentric_swap
    apply barycentricInterior_of_positive_sides
    · have he : orient a c x = -orient c a x := by
        dsimp [orient]
        ring
      rw [he]
      linarith [h.2.2]
    · have he : orient c b x = -orient b c x := by
        dsimp [orient]
        ring
      rw [he]
      linarith [h.2.1]
    · have he : orient b a x = -orient a b x := by
        dsimp [orient]
        ring
      rw [he]
      linarith [h.1]

private theorem continuous_orient (a b : Point) :
    Continuous (fun x : Point => orient a b x) := by
  unfold orient
  fun_prop

theorem isOpen_strictTriangle (a b c : Point) :
    IsOpen {x : Point | strictTriangle a b c x} := by
  have hpab : IsOpen {x : Point | 0 < orient a b x} :=
    isOpen_lt continuous_const (continuous_orient a b)
  have hpbc : IsOpen {x : Point | 0 < orient b c x} :=
    isOpen_lt continuous_const (continuous_orient b c)
  have hpca : IsOpen {x : Point | 0 < orient c a x} :=
    isOpen_lt continuous_const (continuous_orient c a)
  have hnab : IsOpen {x : Point | orient a b x < 0} :=
    isOpen_lt (continuous_orient a b) continuous_const
  have hnbc : IsOpen {x : Point | orient b c x < 0} :=
    isOpen_lt (continuous_orient b c) continuous_const
  have hnca : IsOpen {x : Point | orient c a x < 0} :=
    isOpen_lt (continuous_orient c a) continuous_const
  exact (hpab.inter (hpbc.inter hpca)).union (hnab.inter (hnbc.inter hnca))

/-- A strict determinant witness belongs to the topological interior of the
actual filled triangle. This direction is enough for every overlap witness. -/
theorem strictTriangle_mem_interior {a b c x : Point}
    (hx : strictTriangle a b c x) : x ∈ interior (closedTriangle a b c) := by
  have hsub : {y : Point | strictTriangle a b c y} ⊆ closedTriangle a b c := by
    intro y hy
    rcases strictTriangle_barycentric hy with ⟨u, v, w, hu, hv, hw, hs, he⟩
    exact ⟨u, v, w, hu.le, hv.le, hw.le, hs, he⟩
  have hopen := isOpen_strictTriangle a b c
  have hmem : x ∈ interior {y : Point | strictTriangle a b c y} := by
    rw [hopen.interior_eq]
    exact hx
  exact interior_mono hsub hmem

/-- Passing to a larger polygon preserves the interior witness. In particular,
the auxiliary triangle `ACD` can witness overlap with the entire base without
introducing a cut along its diagonal. -/
theorem strictTriangle_mem_polygon_interior {a b c x : Point} {polygon : Set Point}
    (hsub : closedTriangle a b c ⊆ polygon) (hx : strictTriangle a b c x) :
    x ∈ interior polygon :=
  interior_mono hsub (strictTriangle_mem_interior hx)

/-- Positive vertical rescaling multiplies every signed area by its factor. -/
theorem orient_physical (t : ℝ) (a b c : Point) :
    orient (physicalPoint t a) (physicalPoint t b) (physicalPoint t c) =
      t * orient a b c := by
  dsimp [orient, physicalPoint]
  ring

theorem strictTriangle_physical_iff {t : ℝ} (ht : 0 < t)
    (a b c x : Point) :
    strictTriangle (physicalPoint t a) (physicalPoint t b)
        (physicalPoint t c) (physicalPoint t x) ↔ strictTriangle a b c x := by
  have hp (z : ℝ) : 0 < t * z ↔ 0 < z := by
    simpa only [mul_zero] using (mul_lt_mul_left ht : t * 0 < t * z ↔ 0 < z)
  have hn (z : ℝ) : t * z < 0 ↔ z < 0 := by
    simpa only [mul_zero] using (mul_lt_mul_left ht : t * z < t * 0 ↔ z < 0)
  simp only [strictTriangle, orient_physical, hp, hn]

/-- The weighted metric is exactly the ordinary squared Euclidean distance
after the physical rescaling. -/
theorem metricSq_physical (t : ℝ) (a b : Point) :
    metricSq 1 (physicalPoint t a) (physicalPoint t b) =
      metricSq (t ^ 2) a b := by
  dsimp [metricSq, physicalPoint]
  ring

/-- Ordinary squared Euclidean distance in the three-dimensional coordinate
space containing the original faces. -/
def spatialMetricSq (a b : ℝ × ℝ × ℝ) : ℝ :=
  (b.1 - a.1) ^ 2 + (b.2.1 - a.2.1) ^ 2 + (b.2.2 - a.2.2) ^ 2

theorem vertex3_metricSq (t : ℝ) (a b : Vertex) :
    spatialMetricSq (vertex3 t a) (vertex3 t b) = lenSq (t ^ 2) a b := by
  dsimp [spatialMetricSq, vertex3, lenSq, lenCoeff]
  push_cast
  ring

/-- Thus the length condition used by a rigid tree net is the ordinary
three-dimensional-to-two-dimensional length condition after normalization. -/
theorem physical_metric_matches_vertices {t : ℝ} {a b : Point} {u v : Vertex}
    (h : metricSq (t ^ 2) a b = lenSq (t ^ 2) u v) :
    metricSq 1 (physicalPoint t a) (physicalPoint t b) =
      spatialMetricSq (vertex3 t u) (vertex3 t v) := by
  rw [metricSq_physical, vertex3_metricSq]
  exact h

theorem sqrt_rescaling_preserves_strictTriangle {r : ℝ} (hr : 0 < r)
    (a b c x : Point) :
    strictTriangle (physicalPoint (Real.sqrt r) a)
        (physicalPoint (Real.sqrt r) b) (physicalPoint (Real.sqrt r) c)
        (physicalPoint (Real.sqrt r) x) ↔ strictTriangle a b c x :=
  strictTriangle_physical_iff (Real.sqrt_pos.2 hr) a b c x

/-- The inner product of the shared-edge vector and the third-vertex vector
for the positive definite metric used in normalized coordinates. -/
def edgeDot (r : ℝ) (a b z : Point) : ℝ :=
  (b.1 - a.1) * (z.1 - a.1) + r * (b.2 - a.2) * (z.2 - a.2)

theorem metricSq_subtract (r : ℝ) (a b z : Point) :
    metricSq r b z = metricSq r a z + metricSq r a b -
      2 * edgeDot r a b z := by
  dsimp [metricSq, edgeDot]
  ring

theorem gram_identity (r : ℝ) (a b z : Point) :
    metricSq r a b * metricSq r a z =
      (edgeDot r a b z) ^ 2 + r * (orient a b z) ^ 2 := by
  dsimp [metricSq, edgeDot, orient]
  ring

/-- With the hinge fixed, lengths and a strict side determine the third vertex
uniquely. This is the geometric ingredient needed to justify the canonical
development from independently specified rigid-face placements. -/
theorem rigid_triangle_unique {r : ℝ} (hr : 0 < r)
    {a b z w : Point} (hab : 0 < metricSq r a b)
    (haz : metricSq r a z = metricSq r a w)
    (hbz : metricSq r b z = metricSq r b w)
    (hz : orient a b z < 0) (hw : orient a b w < 0) : z = w := by
  have hdot : edgeDot r a b z = edgeDot r a b w := by
    linarith [metricSq_subtract r a b z, metricSq_subtract r a b w]
  have hs : r * (orient a b z) ^ 2 = r * (orient a b w) ^ 2 := by
    have hzgram := gram_identity r a b z
    have hwgram := gram_identity r a b w
    rw [haz, hdot] at hzgram
    linarith
  have hsq : (orient a b z) ^ 2 = (orient a b w) ^ 2 :=
    mul_left_cancel₀ (ne_of_gt hr) hs
  have hsum : orient a b z + orient a b w ≠ 0 := by linarith
  have hprod : (orient a b z - orient a b w) *
      (orient a b z + orient a b w) = 0 := by nlinarith [hsq]
  have horient : orient a b z = orient a b w := by
    rcases mul_eq_zero.mp hprod with h | h
    · exact sub_eq_zero.mp h
    · exact False.elim (hsum h)
  have hx : metricSq r a b * (z.1 - w.1) = 0 := by
    calc
      metricSq r a b * (z.1 - w.1) =
          (b.1 - a.1) * (edgeDot r a b z - edgeDot r a b w) -
          r * (b.2 - a.2) * (orient a b z - orient a b w) := by
            dsimp [metricSq, edgeDot, orient]
            ring
      _ = 0 := by rw [hdot, horient]; ring
  have hy : metricSq r a b * (z.2 - w.2) = 0 := by
    calc
      metricSq r a b * (z.2 - w.2) =
          (b.2 - a.2) * (edgeDot r a b z - edgeDot r a b w) +
          (b.1 - a.1) * (orient a b z - orient a b w) := by
            dsimp [metricSq, edgeDot, orient]
            ring
      _ = 0 := by rw [hdot, horient]; ring
  have hx0 : z.1 - w.1 = 0 :=
    (mul_eq_zero.mp hx).resolve_left (ne_of_gt hab)
  have hy0 : z.2 - w.2 = 0 :=
    (mul_eq_zero.mp hy).resolve_left (ne_of_gt hab)
  exact Prod.ext (sub_eq_zero.mp hx0) (sub_eq_zero.mp hy0)

/-- Algebraic hinge placement in the weighted plane. The perpendicular vector
is `(r * dy, -dx)`, as required by the physical vertical rescaling. -/
def rightHinge (r : ℝ) (a b : Point) (α σ : ℝ) : Point :=
  (a.1 + α * (b.1 - a.1) + r * σ * (b.2 - a.2),
   a.2 + α * (b.2 - a.2) - σ * (b.1 - a.1))

theorem rightHinge_metric_left (r : ℝ) (a b : Point) (α σ : ℝ) :
    metricSq r a (rightHinge r a b α σ) =
      (α ^ 2 + r * σ ^ 2) * metricSq r a b := by
  dsimp [metricSq, rightHinge]
  ring

theorem rightHinge_metric_right (r : ℝ) (a b : Point) (α σ : ℝ) :
    metricSq r b (rightHinge r a b α σ) =
      ((α - 1) ^ 2 + r * σ ^ 2) * metricSq r a b := by
  dsimp [metricSq, rightHinge]
  ring

theorem rightHinge_orient (r : ℝ) (a b : Point) (α σ : ℝ) :
    orient a b (rightHinge r a b α σ) = -σ * metricSq r a b := by
  dsimp [metricSq, rightHinge, orient]
  ring

/-- The radical hinge formula really realizes its three lengths and the
required side. Its Gram identity is a polynomial identity in the original
spatial coordinates, rather than an assertion that a development exists. -/
theorem rightHinge_preserves_lengths {r u v S : ℝ} {a b : Point}
    (hab : 0 < metricSq r a b) (hS : 0 < S)
    (hGram : 4 * metricSq r a b * u -
      (metricSq r a b + u - v) ^ 2 = 4 * r * S) :
    let L := metricSq r a b
    let H := rightHinge r a b ((L + u - v) / (2 * L)) (Real.sqrt S / L)
    metricSq r a H = u ∧ metricSq r b H = v ∧ orient a b H < 0 := by
  let L := metricSq r a b
  let α := (L + u - v) / (2 * L)
  let σ := Real.sqrt S / L
  have hL : L ≠ 0 := ne_of_gt hab
  have ha : α * L = (L + u - v) / 2 := by
    dsimp [α]
    field_simp [hL]
    ring
  have hs : σ * L = Real.sqrt S := by
    dsimp [σ]
    exact div_mul_cancel₀ _ hL
  have hsquare : (Real.sqrt S) ^ 2 = S := Real.sq_sqrt hS.le
  change metricSq r a (rightHinge r a b α σ) = u ∧
    metricSq r b (rightHinge r a b α σ) = v ∧
    orient a b (rightHinge r a b α σ) < 0
  have hleft : metricSq r a (rightHinge r a b α σ) * L = u * L := by
    calc
      metricSq r a (rightHinge r a b α σ) * L =
          (α * L) ^ 2 + r * (σ * L) ^ 2 := by
            rw [rightHinge_metric_left]
            dsimp [L]
            ring
      _ = u * L := by
        rw [ha, hs, hsquare]
        dsimp [L]
        nlinarith [hGram]
  have hright : metricSq r b (rightHinge r a b α σ) * L = v * L := by
    calc
      metricSq r b (rightHinge r a b α σ) * L =
          ((α - 1) * L) ^ 2 + r * (σ * L) ^ 2 := by
            rw [rightHinge_metric_right]
            dsimp [L]
            ring
      _ = (α * L - L) ^ 2 + r * (σ * L) ^ 2 := by ring
      _ = v * L := by
        rw [ha, hs, hsquare]
        dsimp [L]
        nlinarith [hGram]
  refine ⟨mul_right_cancel₀ hL hleft, mul_right_cancel₀ hL hright, ?_⟩
  rw [rightHinge_orient]
  change -σ * L < 0
  rw [neg_mul, hs]
  exact neg_neg_of_pos (Real.sqrt_pos.2 hS)

/-- The three spatial length polynomials satisfy the planar Gram identity.
It is proved by ring arithmetic from the supplied three-dimensional vertices. -/
theorem hinge_gram_identity (r : ℝ) (pf cf : Face) :
    let h := hinge pf cf
    4 * lenSq r h.1 h.2.1 * lenSq r h.1 h.2.2 -
      (lenSq r h.1 h.2.1 + lenSq r h.1 h.2.2 - lenSq r h.2.1 h.2.2) ^ 2 =
      4 * r * ((hingeU pf cf : ℝ) + (hingeV pf cf : ℝ) * r) := by
  dsimp [lenSq, lenCoeff, hingeU, hingeV, crossOriginal]
  push_cast
  ring

theorem hinge_length_pos {r : ℝ} (hr : 0 ≤ r) (pf cf : Face) :
    0 < lenSq r (hinge pf cf).1 (hinge pf cf).2.1 := by
  fin_cases pf <;> fin_cases cf <;>
    norm_num [hinge, lenSq, lenCoeff, originalVertex] <;> nlinarith

theorem hinge_radicand_pos {r : ℝ} (hr : 0 ≤ r) (pf cf : Face) :
    0 < (hingeU pf cf : ℝ) + (hingeV pf cf : ℝ) * r := by
  fin_cases pf <;> fin_cases cf <;>
    norm_num [hingeU, hingeV, hinge, crossOriginal, originalVertex] <;> nlinarith

/-- The canonical child realizes the independently prescribed lengths and the
outward side whenever its two shared endpoints already realize the hinge. -/
theorem childPoint_metric {r : ℝ} (hr : 0 ≤ r) (pf cf : Face)
    (old : Placement)
    (hbase : metricSq r (old (hinge pf cf).1) (old (hinge pf cf).2.1) =
      lenSq r (hinge pf cf).1 (hinge pf cf).2.1) :
    metricSq r (old (hinge pf cf).1) (childPoint r pf cf old) =
        lenSq r (hinge pf cf).1 (hinge pf cf).2.2 ∧
    metricSq r (old (hinge pf cf).2.1) (childPoint r pf cf old) =
        lenSq r (hinge pf cf).2.1 (hinge pf cf).2.2 ∧
    orient (old (hinge pf cf).1) (old (hinge pf cf).2.1)
      (childPoint r pf cf old) < 0 := by
  have hab : 0 < metricSq r (old (hinge pf cf).1) (old (hinge pf cf).2.1) := by
    rw [hbase]
    exact hinge_length_pos hr pf cf
  have hS := hinge_radicand_pos hr pf cf
  have hg := hinge_gram_identity r pf cf
  dsimp only at hg
  rw [← hbase] at hg
  have hv := rightHinge_preserves_lengths hab hS hg
  simpa only [hbase, childPoint, rightHinge] using hv

/-- An independently specified rigid child on the outward side equals the
canonical child. No recursive-development equation is assumed. -/
theorem childPoint_unique {r : ℝ} (hr : 0 < r) (pf cf : Face)
    (old : Placement) (z : Point)
    (hbase : metricSq r (old (hinge pf cf).1) (old (hinge pf cf).2.1) =
      lenSq r (hinge pf cf).1 (hinge pf cf).2.1)
    (hac : metricSq r (old (hinge pf cf).1) z =
      lenSq r (hinge pf cf).1 (hinge pf cf).2.2)
    (hbc : metricSq r (old (hinge pf cf).2.1) z =
      lenSq r (hinge pf cf).2.1 (hinge pf cf).2.2)
    (hside : orient (old (hinge pf cf).1) (old (hinge pf cf).2.1) z < 0) :
    z = childPoint r pf cf old := by
  have hc := childPoint_metric hr.le pf cf old hbase
  have hab : 0 < metricSq r (old (hinge pf cf).1) (old (hinge pf cf).2.1) := by
    rw [hbase]
    exact hinge_length_pos hr.le pf cf
  exact rigid_triangle_unique hr hab (hac.trans hc.1.symm)
    (hbc.trans hc.2.1.symm) hside hc.2.2

end Ununfoldability.EuclideanBridge
