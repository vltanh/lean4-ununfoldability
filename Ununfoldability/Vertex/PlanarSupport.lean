module

public import Ununfoldability.Vertex.ExposedVertices
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

@[expose] public section

noncomputable section

/-!
# Planar support functionals and actual extreme points

A noncollinear triple supplies an explicit linear functional taking values
on both sides of its first point. Together with the finite perturbation
theorem, this supplies the no-common-center argument for strict antipodal
pairs. Unique strict extrema are also proved to be actual exposed and
extreme points, so a second endpoint found by minimization remains a hull
vertex.

These are statements about point sets and continuous linear functionals.
They do not assume cyclic order or any certificate-defined support model.
-/

namespace Ununfoldability.Vertex

open Set

/-- Oriented doubled area of a planar triangle. -/
def planarArea (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- A division-free functional whose differences on `b-a` and `c-a` are
the negative and positive oriented areas, respectively. -/
def planarSandwichFunctional (a b c : ℝ × ℝ) : StrongDual ℝ (ℝ × ℝ) :=
  (-(c.2 - a.2) - (b.2 - a.2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    ((c.1 - a.1) + (b.1 - a.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem planarSandwichFunctional_left (a b c : ℝ × ℝ) :
    planarSandwichFunctional a b c b - planarSandwichFunctional a b c a =
      -planarArea a b c := by
  simp [planarSandwichFunctional, planarArea]
  ring

theorem planarSandwichFunctional_right (a b c : ℝ × ℝ) :
    planarSandwichFunctional a b c c - planarSandwichFunctional a b c a =
      planarArea a b c := by
  simp [planarSandwichFunctional, planarArea]
  ring

/-- A noncollinear triple gives a functional for which the first point is
neither a minimizer nor a maximizer. Reversing the functional handles both
orientations, with no division or normalization. -/
theorem exists_sandwich_of_area_ne_zero {a b c : ℝ × ℝ}
    (harea : planarArea a b c ≠ 0) :
    ∃ f : StrongDual ℝ (ℝ × ℝ), f b < f a ∧ f a < f c := by
  have hleft := planarSandwichFunctional_left a b c
  have hright := planarSandwichFunctional_right a b c
  rcases lt_or_gt_of_ne harea with hnegative | hpositive
  · refine ⟨-(planarSandwichFunctional a b c), ?_, ?_⟩
    · simp only [neg_apply]
      linarith
    · simp only [neg_apply]
      linarith
  · exact ⟨planarSandwichFunctional a b c, by linarith, by linarith⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A strict unique maximizer on any point set is an exposed point of that
set. No finiteness or convexity hypothesis is needed for this implication. -/
theorem mem_exposedPoints_of_strict_maximum {s : Set E} {a : E}
    (ha : a ∈ s) (f : StrongDual ℝ E)
    (hstrict : ∀ x ∈ s, x ≠ a → f x < f a) :
    a ∈ s.exposedPoints ℝ := by
  refine ⟨ha, f, ?_⟩
  intro x hx
  by_cases hxa : x = a
  · exact ⟨by simp [hxa], fun _ => hxa⟩
  · exact ⟨(hstrict x hx hxa).le,
      fun hreverse => False.elim ((not_le_of_gt (hstrict x hx hxa)) hreverse)⟩

theorem mem_extremePoints_of_strict_maximum {s : Set E} {a : E}
    (ha : a ∈ s) (f : StrongDual ℝ E)
    (hstrict : ∀ x ∈ s, x ≠ a → f x < f a) :
    a ∈ s.extremePoints ℝ :=
  exposedPoints_subset_extremePoints
    (mem_exposedPoints_of_strict_maximum ha f hstrict)

theorem mem_exposedPoints_of_strict_minimum {s : Set E} {a : E}
    (ha : a ∈ s) (f : StrongDual ℝ E)
    (hstrict : ∀ x ∈ s, x ≠ a → f a < f x) :
    a ∈ s.exposedPoints ℝ := by
  apply mem_exposedPoints_of_strict_maximum ha (-f)
  intro x hx hxa
  simpa using hstrict x hx hxa

theorem mem_extremePoints_of_strict_minimum {s : Set E} {a : E}
    (ha : a ∈ s) (f : StrongDual ℝ E)
    (hstrict : ∀ x ∈ s, x ≠ a → f a < f x) :
    a ∈ s.extremePoints ℝ :=
  exposedPoints_subset_extremePoints
    (mem_exposedPoints_of_strict_minimum ha f hstrict)

/-- Both endpoints of an actual strict antipodal pair are actual extreme
points of the convex hull. This bridges the minimization construction to
the vertex type of the strict-antipodal graph. -/
theorem strict_antipodal_endpoints_extreme {s : Set E} {a b : E}
    (ha : a ∈ s) (hb : b ∈ s) (f : StrongDual ℝ E)
    (hmin : ∀ x ∈ convexHull ℝ s, x ≠ a → f a < f x)
    (hmax : ∀ x ∈ convexHull ℝ s, x ≠ b → f x < f b) :
    a ∈ (convexHull ℝ s).extremePoints ℝ ∧
      b ∈ (convexHull ℝ s).extremePoints ℝ :=
  ⟨mem_extremePoints_of_strict_minimum (subset_convexHull ℝ s ha) f hmin,
    mem_extremePoints_of_strict_maximum (subset_convexHull ℝ s hb) f hmax⟩

end Ununfoldability.Vertex

end
