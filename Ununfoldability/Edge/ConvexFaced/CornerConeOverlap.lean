module

public import Ununfoldability.Vertex.PolygonRegionTools
public import Mathlib.Tactic

@[expose] public section

noncomputable section

/-!
# From strict incident-edge cones to actual interior overlap

Two convex filled planar regions contain a common corner `o` and two
noncollinear incident endpoints each. A direction whose four determinants
are strictly positive lies strictly between both pairs of incident rays.
The theorem constructs a sufficiently small point in that direction that
belongs to the actual interiors of both regions.

The proof uses the triangles with vertices `o`, `o + u`, and `o + v`
inside the original convex regions. Cramer's rule gives their barycentric
coordinates, and strict inequalities give an open neighborhood contained
in each region. In particular, actual polygon interiors, continuity of an
assumed overlap predicate, or a conclusion-shaped overlap certificate are
not hypotheses.

The shared-hinge corollaries derive the orientation rule from actual
nonoverlap: other incident rays lie on opposite sides of the hinge line,
so consecutive corner determinants have the same sign when nonzero.

This component does not yet derive a shared strict direction from an
excessive sum of corner angles or from arbitrary retained face placements.
Those are separate geometric steps, as is construction of the concrete
embedded surface. All declarations are uncompiled Lean drafts.
-/

namespace Ununfoldability.Edge.ConvexFaced

open Set Ununfoldability.Vertex

def cornerDet (u v : Plane) : ℝ := u.1 * v.2 - u.2 * v.1

theorem cornerDet_swap (u v : Plane) : cornerDet u v = -cornerDet v u := by
  dsimp [cornerDet]
  ring

/-- The coefficient of `u` in the ordered basis `(u,v)`. -/
def firstCornerCoordinate (u v p : Plane) : ℝ :=
  cornerDet p v / cornerDet u v

/-- The coefficient of `v` in the ordered basis `(u,v)`. -/
def secondCornerCoordinate (u v p : Plane) : ℝ :=
  cornerDet u p / cornerDet u v

theorem cornerCoordinate_reconstruct (u v p : Plane) (hdet : cornerDet u v ≠ 0) :
    firstCornerCoordinate u v p • u + secondCornerCoordinate u v p • v = p := by
  dsimp [cornerDet] at hdet
  apply Prod.ext <;>
    dsimp [firstCornerCoordinate, secondCornerCoordinate, cornerDet] <;>
    field_simp [hdet] <;> ring

theorem firstCornerCoordinate_smul (u v p : Plane) (t : ℝ) :
    firstCornerCoordinate u v (t • p) = t * firstCornerCoordinate u v p := by
  dsimp [firstCornerCoordinate, cornerDet]
  ring

theorem secondCornerCoordinate_smul (u v p : Plane) (t : ℝ) :
    secondCornerCoordinate u v (t • p) = t * secondCornerCoordinate u v p := by
  dsimp [secondCornerCoordinate, cornerDet]
  ring

theorem continuous_firstCornerCoordinate (u v : Plane) :
    Continuous (firstCornerCoordinate u v) := by
  unfold firstCornerCoordinate cornerDet
  fun_prop

theorem continuous_secondCornerCoordinate (u v : Plane) :
    Continuous (secondCornerCoordinate u v) := by
  unfold secondCornerCoordinate cornerDet
  fun_prop

/-- Strict positive barycentric coordinates in the actual incident-edge
triangle put a point in the interior of any convex region containing it. -/
theorem mem_interior_of_corner_coordinates {A : Set Plane} (hA : Convex ℝ A)
    (o u v p : Plane) (ho : o ∈ A) (hu : o + u ∈ A) (hv : o + v ∈ A)
    (hdet : cornerDet u v ≠ 0)
    (hfirst : 0 < firstCornerCoordinate u v (p - o))
    (hsecond : 0 < secondCornerCoordinate u v (p - o))
    (hsum : firstCornerCoordinate u v (p - o) +
      secondCornerCoordinate u v (p - o) < 1) :
    p ∈ interior A := by
  let U : Set Plane := {x |
    0 < firstCornerCoordinate u v (x - o) ∧
      0 < secondCornerCoordinate u v (x - o) ∧
      firstCornerCoordinate u v (x - o) + secondCornerCoordinate u v (x - o) < 1}
  have hfirstCont : Continuous (fun x : Plane => firstCornerCoordinate u v (x - o)) :=
    (continuous_firstCornerCoordinate u v).comp (continuous_id.sub continuous_const)
  have hsecondCont : Continuous (fun x : Plane => secondCornerCoordinate u v (x - o)) :=
    (continuous_secondCornerCoordinate u v).comp (continuous_id.sub continuous_const)
  have hopen : IsOpen U := by
    exact (isOpen_lt continuous_const hfirstCont).inter
      ((isOpen_lt continuous_const hsecondCont).inter
        (isOpen_lt (hfirstCont.add hsecondCont) continuous_const))
  have hsub : U ⊆ A := by
    rintro x ⟨hx, hy, hxy⟩
    have htriangle := three_combo_mem_convexHull (S := A) ho hu hv
      (1 - firstCornerCoordinate u v (x - o) - secondCornerCoordinate u v (x - o))
      (firstCornerCoordinate u v (x - o)) (secondCornerCoordinate u v (x - o))
      (by linarith) hx.le hy.le (by ring)
    have hhull : convexHull ℝ A ⊆ A :=
      convexHull_min (by intro z hz; exact hz) hA
    have hm := hhull htriangle
    have heq :
        (1 - firstCornerCoordinate u v (x - o) - secondCornerCoordinate u v (x - o)) • o +
          firstCornerCoordinate u v (x - o) • (o + u) +
          secondCornerCoordinate u v (x - o) • (o + v) = x := by
      calc
        _ = o + (firstCornerCoordinate u v (x - o) • u +
            secondCornerCoordinate u v (x - o) • v) := by
          apply Prod.ext <;> dsimp <;> ring
        _ = o + (x - o) := congrArg (fun q : Plane => o + q)
          (cornerCoordinate_reconstruct u v (x - o) hdet)
        _ = x := by abel
    exact heq ▸ hm
  exact interior_maximal hsub hopen ⟨hfirst, hsecond, hsum⟩

/-- Four strict determinant tests on an explicit direction imply genuine
interior overlap of the two actual convex regions. The corner may be anywhere
in the plane, and the incident edge lengths need not be normalized. -/
theorem interior_overlap_of_strict_corner_determinants
    {A B : Set Plane} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (o u v a b w : Plane)
    (hoA : o ∈ A) (hu : o + u ∈ A) (hv : o + v ∈ A)
    (hoB : o ∈ B) (ha : o + a ∈ B) (hb : o + b ∈ B)
    (huv : 0 < cornerDet u v) (hab : 0 < cornerDet a b)
    (huw : 0 < cornerDet u w) (hwv : 0 < cornerDet w v)
    (haw : 0 < cornerDet a w) (hwb : 0 < cornerDet w b) :
    (interior A ∩ interior B).Nonempty := by
  let α := firstCornerCoordinate u v w
  let β := secondCornerCoordinate u v w
  let γ := firstCornerCoordinate a b w
  let δ := secondCornerCoordinate a b w
  have hα : 0 < α := by
    dsimp [α, firstCornerCoordinate]
    exact div_pos hwv huv
  have hβ : 0 < β := by
    dsimp [β, secondCornerCoordinate]
    exact div_pos huw huv
  have hγ : 0 < γ := by
    dsimp [γ, firstCornerCoordinate]
    exact div_pos hwb hab
  have hδ : 0 < δ := by
    dsimp [δ, secondCornerCoordinate]
    exact div_pos haw hab
  let denominator : ℝ := α + β + γ + δ + 1
  let t : ℝ := 1 / denominator
  have hden : 0 < denominator := by dsimp [denominator]; linarith
  have ht : 0 < t := by dsimp [t]; exact one_div_pos.mpr hden
  have htd : t * denominator = 1 := by
    dsimp [t]
    exact div_mul_cancel₀ 1 (ne_of_gt hden)
  have hfirstSum : t * α + t * β < 1 := by
    have hrest : 0 < t * (γ + δ + 1) := mul_pos ht (by linarith)
    dsimp [denominator] at htd
    nlinarith
  have hsecondSum : t * γ + t * δ < 1 := by
    have hrest : 0 < t * (α + β + 1) := mul_pos ht (by linarith)
    dsimp [denominator] at htd
    nlinarith
  have hbase : (o + t • w) - o = t • w := by abel
  refine ⟨o + t • w, ?_, ?_⟩
  · apply mem_interior_of_corner_coordinates hA o u v (o + t • w)
      hoA hu hv (ne_of_gt huv)
    · simp only [hbase, firstCornerCoordinate_smul]
      exact mul_pos ht hα
    · simp only [hbase, secondCornerCoordinate_smul]
      exact mul_pos ht hβ
    · simp only [hbase, firstCornerCoordinate_smul, secondCornerCoordinate_smul]
      exact hfirstSum
  · apply mem_interior_of_corner_coordinates hB o a b (o + t • w)
      hoB ha hb (ne_of_gt hab)
    · simp only [hbase, firstCornerCoordinate_smul]
      exact mul_pos ht hγ
    · simp only [hbase, secondCornerCoordinate_smul]
      exact mul_pos ht hδ
    · simp only [hbase, firstCornerCoordinate_smul, secondCornerCoordinate_smul]
      exact hsecondSum

/-- If two convex faces share a ray from a corner and their other incident
endpoints lie strictly on the same side of its line, their actual interiors
overlap. Both choices of orientation are covered by the determinant product.

The witness direction is `u + t • v`, where
`t = |det(u,w)| / (|det(v,w)| + 1)`. Thus it is derived from the given
endpoints, rather than supplied as an overlap assumption. -/
theorem interior_overlap_of_same_side_at_hinge
    {A B : Set Plane} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (o u v w : Plane)
    (hoA : o ∈ A) (huA : o + u ∈ A) (hv : o + v ∈ A)
    (hoB : o ∈ B) (huB : o + u ∈ B) (hw : o + w ∈ B)
    (hside : 0 < cornerDet u v * cornerDet u w) :
    (interior A ∩ interior B).Nonempty := by
  let D : ℝ := cornerDet u w
  let C : ℝ := cornerDet v w
  have hDne : D ≠ 0 := by
    intro hzero
    change cornerDet u w = 0 at hzero
    rw [hzero, mul_zero] at hside
    linarith
  let t : ℝ := |D| / (|C| + 1)
  have hden : 0 < |C| + 1 := by positivity
  have ht : 0 < t := by
    dsimp [t]
    exact div_pos (abs_pos.mpr hDne) hden
  have htd : t * (|C| + 1) = |D| := by
    dsimp [t]
    exact div_mul_cancel₀ |D| (ne_of_gt hden)
  let q : Plane := u + t • v
  have huq : cornerDet u q = t * cornerDet u v := by
    dsimp [q, cornerDet]
    ring
  have hqv : cornerDet q v = cornerDet u v := by
    dsimp [q, cornerDet]
    ring
  have hqw : cornerDet q w = D + t * C := by
    dsimp [q, D, C, cornerDet]
    ring
  rcases lt_or_gt_of_ne hDne with hDneg | hDpos
  · have hVneg : cornerDet u v < 0 := by
      by_contra hn
      have hprod : cornerDet u v * D ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_not_gt hn) hDneg.le
      exact not_lt_of_ge hprod hside
    have hupper : t * C ≤ t * |C| :=
      mul_le_mul_of_nonneg_left (le_abs_self C) ht.le
    have htd' : t * (|C| + 1) = -D := by
      simpa only [abs_of_neg hDneg] using htd
    have hqwneg : cornerDet q w < 0 := by
      rw [hqw]
      nlinarith
    have hvu : 0 < cornerDet v u := by
      rw [cornerDet_swap v u]
      linarith
    have hwu : 0 < cornerDet w u := by
      rw [cornerDet_swap w u]
      change 0 < -D
      linarith
    have hvq : 0 < cornerDet v q := by
      rw [cornerDet_swap v q, hqv]
      linarith
    have hqu : 0 < cornerDet q u := by
      rw [cornerDet_swap q u, huq]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg ht hVneg)
    have hwq : 0 < cornerDet w q := by
      rw [cornerDet_swap w q]
      exact neg_pos.mpr hqwneg
    exact interior_overlap_of_strict_corner_determinants hA hB o v u w u q
      hoA hv huA hoB hw huB hvu hwu hvq hqu hwq hqu
  · have hVpos : 0 < cornerDet u v := by
      by_contra hn
      have hprod : cornerDet u v * D ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hDpos.le
      exact not_lt_of_ge hprod hside
    have hlower : -(t * |C|) ≤ t * C := by
      have h := mul_le_mul_of_nonneg_left (neg_abs_le C) ht.le
      simpa only [mul_neg] using h
    have htd' : t * (|C| + 1) = D := by
      simpa only [abs_of_pos hDpos] using htd
    have hqwpos : 0 < cornerDet q w := by
      rw [hqw]
      nlinarith
    have huqpos : 0 < cornerDet u q := by
      rw [huq]
      exact mul_pos ht hVpos
    have hqvpos : 0 < cornerDet q v := by
      rw [hqv]
      exact hVpos
    exact interior_overlap_of_strict_corner_determinants hA hB o u v u w q
      hoA huA hv hoB huB hw hVpos hDpos huqpos hqvpos huqpos hqwpos

/-- Actual interior nonoverlap forces the two other incident rays to lie
on opposite sides of the shared hinge line, unless a corner is flat. This
is a necessary geometric orientation rule, derived from convexity. -/
theorem determinant_product_nonpos_of_disjoint_at_hinge
    {A B : Set Plane} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (o u v w : Plane)
    (hoA : o ∈ A) (huA : o + u ∈ A) (hv : o + v ∈ A)
    (hoB : o ∈ B) (huB : o + u ∈ B) (hw : o + w ∈ B)
    (hdisjoint : Disjoint (interior A) (interior B)) :
    cornerDet u v * cornerDet u w ≤ 0 := by
  by_contra hn
  obtain ⟨p, hpA, hpB⟩ := interior_overlap_of_same_side_at_hinge hA hB o u v w
    hoA huA hv hoB huB hw (lt_of_not_ge hn)
  exact Set.disjoint_left.mp hdisjoint hpA hpB

/-- Written in fan order `(u,v,w)`, the shared-hinge rule says that the
two successive corner orientations agree whenever neither is degenerate. -/
theorem successive_determinant_product_nonneg_of_disjoint
    {A B : Set Plane} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (o u v w : Plane)
    (hoA : o ∈ A) (hu : o + u ∈ A) (hvA : o + v ∈ A)
    (hoB : o ∈ B) (hvB : o + v ∈ B) (hw : o + w ∈ B)
    (hdisjoint : Disjoint (interior A) (interior B)) :
    0 ≤ cornerDet u v * cornerDet v w := by
  have h := determinant_product_nonpos_of_disjoint_at_hinge hA hB o v u w
    hoA hvA hu hoB hvB hw hdisjoint
  rw [cornerDet_swap v u] at h
  nlinarith

end Ununfoldability.Edge.ConvexFaced

end
