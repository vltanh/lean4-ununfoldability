module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Convex.Extreme

@[expose] public section

/-!
# Convex-hull facts used by the conservative support models

These statements concern actual point sets and linear functionals. Bounds
on a polygon's vertices extend to its entire convex hull, and a point
omitted from a local hull's generating vertices cannot be a global extreme
point. Thus the hull exclusion is geometric, not a convention imposed on
the finite certificate.

These lemmas do not yet establish the existence or cyclic order of a
polygon's strict antipodal pairs. They also do not prove that a general
embedded polyhedral sphere is represented by the finite map catalogue.
-/

namespace Ununfoldability.Vertex.Minima

open Set

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A closed support slab containing all generating vertices contains
their whole convex hull. No convexity of the original face is assumed. -/
theorem linear_bounds_on_convexHull
    (functional : E →ₗ[ℝ] ℝ) (vertices : Set E) (lower upper : ℝ)
    (hvertices : ∀ x ∈ vertices, lower ≤ functional x ∧ functional x ≤ upper) :
    ∀ x ∈ convexHull ℝ vertices,
      lower ≤ functional x ∧ functional x ≤ upper := by
  have hconvex : Convex ℝ
      {x : E | lower ≤ functional x ∧ functional x ≤ upper} :=
    (convex_halfSpace_ge functional.isLinear lower).inter
      (convex_halfSpace_le functional.isLinear upper)
  intro x hx
  exact convexHull_min (fun y hy => hvertices y hy) hconvex hx

/-- Strict bounds also extend to the convex hull. This is useful after
removing a uniquely exposed support vertex from the generating set. -/
theorem strict_linear_bounds_on_convexHull
    (functional : E →ₗ[ℝ] ℝ) (vertices : Set E) (lower upper : ℝ)
    (hvertices : ∀ x ∈ vertices, lower < functional x ∧ functional x < upper) :
    ∀ x ∈ convexHull ℝ vertices,
      lower < functional x ∧ functional x < upper := by
  have hconvex : Convex ℝ
      {x : E | lower < functional x ∧ functional x < upper} :=
    (convex_halfSpace_gt functional.isLinear lower).inter
      (convex_halfSpace_lt functional.isLinear upper)
  intro x hx
  exact convexHull_min (fun y hy => hvertices y hy) hconvex hx

/-- The same slab bounds hold for any face contained in the vertex hull.
Keeping the whole face intact does not require triangulating that face
in the unfolding construction. -/
theorem linear_bounds_on_face
    (functional : E →ₗ[ℝ] ℝ) (vertices face : Set E) (lower upper : ℝ)
    (hface : face ⊆ convexHull ℝ vertices)
    (hvertices : ∀ x ∈ vertices, lower ≤ functional x ∧ functional x ≤ upper) :
    ∀ x ∈ face, lower ≤ functional x ∧ functional x ≤ upper := by
  intro x hx
  exact linear_bounds_on_convexHull functional vertices lower upper
    hvertices x (hface hx)

/-- Nonextremality persists when a point set is enlarged. The membership
hypothesis is essential: a point outside the smaller set says nothing
about extremality in the larger one. -/
theorem nonextreme_of_nonextreme_subset
    {smallSet largeSet : Set E} {x : E} (hsubset : smallSet ⊆ largeSet)
    (hx : x ∈ smallSet) (hnonextreme : x ∉ smallSet.extremePoints ℝ) :
    x ∉ largeSet.extremePoints ℝ := by
  intro hglobal
  exact hnonextreme
    (inter_extremePoints_subset_extremePoints_of_subset hsubset ⟨hx, hglobal⟩)

/-- If a face vertex lies in the convex hull of the face's selected actual
hull vertices but is not itself one of them, it is not a global hull
vertex. This is the soundness of recording an omitted hull vertex in a
triangular-hull model (and in an actual-hull refinement). -/
theorem omitted_local_hull_point_not_global_extreme
    {localHull globalVertices : Set E} {x : E}
    (hsubset : localHull ⊆ globalVertices)
    (hx : x ∈ convexHull ℝ localHull) (homitted : x ∉ localHull) :
    x ∉ (convexHull ℝ globalVertices).extremePoints ℝ := by
  apply nonextreme_of_nonextreme_subset (convexHull_mono hsubset) hx
  intro hextreme
  exact homitted (extremePoints_convexHull_subset hextreme)

/-- Every global extreme point present in a local face hull must occur
among that local hull's generators. This form is convenient for the union
of all omissions in an assignment of face models. -/
theorem global_extreme_survives_local_hull
    {localHull globalVertices : Set E} {x : E}
    (hsubset : localHull ⊆ globalVertices)
    (hx : x ∈ convexHull ℝ localHull)
    (hglobal : x ∈ (convexHull ℝ globalVertices).extremePoints ℝ) :
    x ∈ localHull := by
  by_contra homitted
  exact omitted_local_hull_point_not_global_extreme hsubset hx homitted hglobal

end Ununfoldability.Vertex.Minima
