module

public import Ununfoldability.Vertex.Minima.CornerExclusion
public import Ununfoldability.Vertex.Minima.TriangleBarycentric

@[expose] public section

noncomputable section

/-! Recover the actual whole-face hull from a complete selected model.
These lemmas remove hull-containment premises from the residual wrappers.
Uncompiled draft. -/

namespace Ununfoldability.Vertex.Minima

open Set

theorem faceVertices_eq_image {g : Incidence} (geom : FaceGeometry g)
    (f : Fin g.faces.length) :
    (faceVertices geom f : Set Plane) =
      geom.vertex f '' ((g.faces.getD f.val []).toFinset : Set Nat) := by
  ext x
  simp only [Finset.mem_coe, mem_faceVertices, Set.mem_image, List.mem_toFinset]

theorem surface_face_hull (S : PolyhedralSurface) (f : Fin S.incidence.faces.length) :
    S.geometry.region f ⊆ convexHull ℝ (faceVertices S.geometry f : Set Plane) := by
  rw [faceVertices_eq_image]
  exact S.face_hull_containment f

theorem point_fin_range (point : Nat → Space) (n : Nat) :
    Set.range (fun i : Fin n => point i.val) = point '' (Finset.range n : Set Nat) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.val, Finset.mem_range.mpr i.isLt, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⟨v, Finset.mem_range.mp hv⟩, rfl⟩

theorem FaceModelRealized.region_subset_hull {g : Incidence} {geom : FaceGeometry g}
    {f : Fin g.faces.length} {m : Model} (hm : FaceModelRealized geom f m)
    (hcomplete : CompleteHullModel (g.faces.getD f.val []) m)
    (hface : geom.region f ⊆ convexHull ℝ (faceVertices geom f : Set Plane)) :
    geom.region f ⊆ convexHull ℝ (geom.vertex f '' (m.hull.toFinset : Set Nat)) := by
  apply hface.trans
  apply convexHull_min
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := (mem_faceVertices geom f x).mp hx
    by_cases hvh : v ∈ m.hull
    · exact subset_convexHull ℝ _ (Set.mem_image_of_mem _ (List.mem_toFinset.mpr hvh))
    · have hvo : v ∈ m.omitted := by
        rw [hcomplete.2]
        simp only [List.mem_filter, Bool.not_eq_true', List.contains_eq_false]
        exact ⟨hv, hvh⟩
      exact (hm.2.2 v hvo).2.2
  · exact convex_convexHull ℝ _

theorem FaceModelRealized.convexHull_eq {g : Incidence} {geom : FaceGeometry g}
    {f : Fin g.faces.length} {m : Model} (hm : FaceModelRealized geom f m)
    (hcomplete : CompleteHullModel (g.faces.getD f.val []) m)
    (hface : geom.region f ⊆ convexHull ℝ (faceVertices geom f : Set Plane)) :
    convexHull ℝ (faceVertices geom f : Set Plane) =
      convexHull ℝ (geom.vertex f '' (m.hull.toFinset : Set Nat)) := by
  apply le_antisymm
  · apply convexHull_min
    · intro x hx
      obtain ⟨v, hv, rfl⟩ := (mem_faceVertices geom f x).mp hx
      exact hm.region_subset_hull hcomplete hface (geom.vertex_mem f v hv)
    · exact convex_convexHull ℝ _
  · apply convexHull_mono
    rintro _ ⟨v, hv, rfl⟩
    exact (mem_faceVertices geom f _).mpr
      ⟨v, hm.2.1 v (List.mem_toFinset.mp hv), rfl⟩

theorem FaceModelRealized.triangleHull {g : Incidence} {geom : FaceGeometry g}
    {f : Fin g.faces.length} {m : Model} (hm : FaceModelRealized geom f m)
    (hcomplete : CompleteHullModel (g.faces.getD f.val []) m)
    (hboundary : SimplePolygonBoundary (g.faces.getD f.val []) (geom.vertex f))
    (hface : geom.region f ⊆ convexHull ℝ (faceVertices geom f : Set Plane))
    (a b c : Nat) (hab : a ≠ b) (hhull : m.hull.toFinset = {a, b, c}) :
    FaceTriangleHull geom f a b c := by
  have ha : a ∈ m.hull := List.mem_toFinset.mp (by rw [hhull]; simp)
  have hb : b ∈ m.hull := List.mem_toFinset.mp (by rw [hhull]; simp)
  have hc : c ∈ m.hull := List.mem_toFinset.mp (by rw [hhull]; simp)
  apply faceTriangleHull_of_containment geom f hboundary a b c
    (hm.2.1 a ha) (hm.2.1 b hb) (hm.2.1 c hc) hab
  simpa only [hhull, Finset.coe_insert, Finset.coe_singleton,
    Set.image_insert_eq, Set.image_singleton] using hm.region_subset_hull hcomplete hface

end Ununfoldability.Vertex.Minima

end
