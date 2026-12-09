module

public import Ununfoldability.Edge.Interval

@[expose] public section

/-!
# Geometric meaning of a checked interval certificate

A certificate consists of an ordinary rational point and rational boxes for
three vertices of each of two triangles. Six strictly positive lower bounds
imply that the real point lies on the interior side of all six real edges.
The final theorem strengthens this to an open ball common to the two triangles'
strict half-plane regions; the conclusion is about real geometry, not a Boolean.

This file deliberately has no assumptions about how the triangles arose. The
canonical-development proof supplies `TrianglesEnclosed` from the arithmetic
soundness lemmas in `Interval.lean`.
-/

namespace Ununfoldability.Certificate

open Ununfoldability.Interval

abbrev RealTriangle := Fin 3 → RPoint
abbrev BoxTriangle := Fin 3 → PointBox

/-- All three real vertices lie in their respective rational coordinate boxes. -/
def TriangleEnclosed (boxes : BoxTriangle) (tri : RealTriangle) : Prop :=
  ∀ i, ContainsPoint (boxes i) (tri i)

/-- The usual strict interior-side inequalities for a counterclockwise
triangle. This is the positive-orientation branch of the orientation-independent
triangle-interior predicate used by the geometric statement. -/
def PositiveTriangle (tri : RealTriangle) (p : RPoint) : Prop :=
  0 < orient (tri 0) (tri 1) p ∧
  0 < orient (tri 1) (tri 2) p ∧
  0 < orient (tri 2) (tri 0) p

/-- A finite rational check on the three edge determinants. -/
def CheckedInside (boxes : BoxTriangle) (p : QPoint) : Prop :=
  0 < (orientBox (boxes 0) (boxes 1) (pointExact p)).lo ∧
  0 < (orientBox (boxes 1) (boxes 2) (pointExact p)).lo ∧
  0 < (orientBox (boxes 2) (boxes 0) (pointExact p)).lo

instance (boxes : BoxTriangle) (p : QPoint) : Decidable (CheckedInside boxes p) :=
  inferInstanceAs (Decidable
    (0 < (orientBox (boxes 0) (boxes 1) (pointExact p)).lo ∧
     0 < (orientBox (boxes 1) (boxes 2) (pointExact p)).lo ∧
     0 < (orientBox (boxes 2) (boxes 0) (pointExact p)).lo))

/-- The six strict inequalities recorded by a common-point certificate. -/
def CheckedCommon (left right : BoxTriangle) (p : QPoint) : Prop :=
  CheckedInside left p ∧ CheckedInside right p

instance (left right : BoxTriangle) (p : QPoint) :
    Decidable (CheckedCommon left right p) :=
  inferInstanceAs (Decidable (CheckedInside left p ∧ CheckedInside right p))

theorem checkedInside_sound
    {boxes : BoxTriangle} {tri : RealTriangle} {p : QPoint}
    (hvertices : TriangleEnclosed boxes tri) (hcheck : CheckedInside boxes p) :
    PositiveTriangle tri (pointReal p) := by
  rcases hcheck with ⟨h01, h12, h20⟩
  exact ⟨orient_pos_of_lo_pos (hvertices 0) (hvertices 1)
      (contains_pointExact p) h01,
    orient_pos_of_lo_pos (hvertices 1) (hvertices 2)
      (contains_pointExact p) h12,
    orient_pos_of_lo_pos (hvertices 2) (hvertices 0)
      (contains_pointExact p) h20⟩

theorem checkedCommon_sound
    {left right : BoxTriangle} {t u : RealTriangle} {p : QPoint}
    (ht : TriangleEnclosed left t) (hu : TriangleEnclosed right u)
    (hcheck : CheckedCommon left right p) :
    PositiveTriangle t (pointReal p) ∧ PositiveTriangle u (pointReal p) :=
  ⟨checkedInside_sound ht hcheck.1, checkedInside_sound hu hcheck.2⟩

/-- This continuity proof depends only on the determinant's explicit polynomial
formula, rather than an abstract interpretation of the certificate. -/
theorem continuous_orient (a b : RPoint) :
    Continuous (fun p : RPoint => orient a b p) := by
  unfold orient
  fun_prop

theorem positiveTriangle_isOpen (tri : RealTriangle) :
    IsOpen {p : RPoint | PositiveTriangle tri p} := by
  have h01 : IsOpen {p : RPoint | 0 < orient (tri 0) (tri 1) p} :=
    isOpen_lt continuous_const (continuous_orient (tri 0) (tri 1))
  have h12 : IsOpen {p : RPoint | 0 < orient (tri 1) (tri 2) p} :=
    isOpen_lt continuous_const (continuous_orient (tri 1) (tri 2))
  have h20 : IsOpen {p : RPoint | 0 < orient (tri 2) (tri 0) p} :=
    isOpen_lt continuous_const (continuous_orient (tri 2) (tri 0))
  exact h01.inter (h12.inter h20)

/-- Strictly positive determinants prove overlap of open regions, so the
certificate cannot be explained by touching edges or a rounded contact. -/
theorem checkedCommon_has_open_ball
    {left right : BoxTriangle} {t u : RealTriangle} {p : QPoint}
    (ht : TriangleEnclosed left t) (hu : TriangleEnclosed right u)
    (hcheck : CheckedCommon left right p) :
    ∃ ε : ℝ, 0 < ε ∧
      Metric.ball (pointReal p) ε ⊆
        {x : RPoint | PositiveTriangle t x ∧ PositiveTriangle u x} := by
  have hopen : IsOpen {x : RPoint | PositiveTriangle t x ∧ PositiveTriangle u x} :=
    (positiveTriangle_isOpen t).inter (positiveTriangle_isOpen u)
  exact Metric.isOpen_iff.mp hopen (pointReal p) (checkedCommon_sound ht hu hcheck)

/-- The strict half-plane inequalities have the usual convex-geometric
meaning: the point is a convex combination of the three vertices with all
three coefficients strictly positive. -/
theorem positiveTriangle_barycentric
    {tri : RealTriangle} {p : RPoint} (h : PositiveTriangle tri p) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
      p.1 = α * (tri 0).1 + β * (tri 1).1 + γ * (tri 2).1 ∧
      p.2 = α * (tri 0).2 + β * (tri 1).2 + γ * (tri 2).2 := by
  let a := tri 0
  let b := tri 1
  let c := tri 2
  let d := orient a b c
  let x := orient b c p
  let y := orient c a p
  let z := orient a b p
  have hx : 0 < x := h.2.1
  have hy : 0 < y := h.2.2
  have hz : 0 < z := h.1
  have hsum : x + y + z = d := by
    dsimp [x, y, z, d, orient]
    ring
  have hd : 0 < d := by linarith
  have hd0 : d ≠ 0 := ne_of_gt hd
  refine ⟨x / d, y / d, z / d, div_pos hx hd, div_pos hy hd,
    div_pos hz hd, ?_, ?_, ?_⟩
  · rw [← add_div, ← add_div, hsum, div_self hd0]
  · change p.1 = x / d * a.1 + y / d * b.1 + z / d * c.1
    field_simp [hd0]
    dsimp [x, y, z, d, orient]
    ring
  · change p.2 = x / d * a.2 + y / d * b.2 + z / d * c.2
    field_simp [hd0]
    dsimp [x, y, z, d, orient]
    ring

end Ununfoldability.Certificate
