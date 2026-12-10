module

public import Ununfoldability.Edge.ConvexFaced.Model
public import Ununfoldability.Vertex.PolygonRegionTools

@[expose] public section

noncomputable section

/-!
# Gluing supported face patches across a line

The geometric separation step of the triangular-bipyramid proof is independent
of the formulas used to develop its triangles. Closed half-plane containment
puts the interior of every whole face in the corresponding open half-plane.
Thus it suffices to check overlap within each of the two patches.

The final construction uses the actual `PolyhedralSurface` and `EdgeLayout`
definitions. Its hypotheses retain the separate obligations to construct rigid
face maps, prove their supporting-line bounds, and supply a connected graph of
whole original hinges. It does not claim those obligations have been discharged
for every triangular bipyramid. All declarations are uncompiled drafts.
-/

namespace Ununfoldability.Edge

open Set Ununfoldability.Vertex

/-- Whole regions on opposite sides of a horizontal line have disjoint
interiors, even when they share more than one boundary point on the line. -/
theorem disjoint_interiors_of_opposite_halfplanes {A B : Set Plane} {h : ℝ}
    (hA : ∀ p ∈ A, h ≤ p.2) (hB : ∀ p ∈ B, p.2 ≤ h) :
    Disjoint (interior A) (interior B) := by
  apply Set.disjoint_left.mpr
  intro p hpA hpB
  have ha : h < p.2 := vertical_bound_lt_interior (fun _ => h) hA hpA
  have hb : p.2 < h := interior_lt_vertical_bound (fun _ => h) hB hpB
  exact (lt_trans ha hb).false

/-- A family of regions split into two supported patches is globally
nonoverlapping once the pairs within each patch are nonoverlapping. -/
theorem pairwise_interiors_disjoint_of_two_halfplanes {ι : Type*}
    (region : ι → Set Plane) (side : ι → Bool) (h : ℝ)
    (upper : ∀ i, side i = true → ∀ p ∈ region i, h ≤ p.2)
    (lower : ∀ i, side i = false → ∀ p ∈ region i, p.2 ≤ h)
    (within : ∀ i j, side i = side j → i ≠ j →
      Disjoint (interior (region i)) (interior (region j))) :
    ∀ i j, i ≠ j → Disjoint (interior (region i)) (interior (region j)) := by
  intro i j hij
  by_cases hs : side i = side j
  · exact within i j hs hij
  · cases hi : side i <;> cases hj : side j
    · exact (hs (hi.trans hj.symm)).elim
    · exact (disjoint_interiors_of_opposite_halfplanes
        (upper j hj) (lower i hi)).symm
    · exact disjoint_interiors_of_opposite_halfplanes
        (upper i hi) (lower j hj)
    · exact (hs (hi.trans hj.symm)).elim

/-- Assemble an actual whole-edge unfolding from two supported patches.
The hinge agreement and connectivity hypotheses refer to original edges;
accidental boundary contacts do not supply connectivity. -/
def EdgeLayout.ofTwoHalfplanes (S : PolyhedralSurface)
    (graph : SimpleGraph (SurfaceFace S))
    (place : SurfaceFace S → Plane → Plane)
    (side : SurfaceFace S → Bool) (h : ℝ)
    (rigid : ∀ f p q, euclideanSq (place f p) (place f q) = euclideanSq p q)
    (hinges : ∀ {f g}, graph.Adj f g →
      ∃ e : S.CommonEdge, e.first = f ∧ e.second = g ∧ AgreesAlong S place e)
    (connected : graph.Connected)
    (upper : ∀ f, side f = true →
      ∀ p ∈ place f '' (S.polygon f).region, h ≤ p.2)
    (lower : ∀ f, side f = false →
      ∀ p ∈ place f '' (S.polygon f).region, p.2 ≤ h)
    (within : ∀ f g, side f = side g → f ≠ g →
      Disjoint (interior (place f '' (S.polygon f).region))
        (interior (place g '' (S.polygon g).region))) : EdgeLayout S where
  graph := graph
  place := place
  rigid := rigid
  hinges := hinges
  connected := connected
  interiors_disjoint := pairwise_interiors_disjoint_of_two_halfplanes
    (fun f => place f '' (S.polygon f).region) side h upper lower within

end Ununfoldability.Edge

end
