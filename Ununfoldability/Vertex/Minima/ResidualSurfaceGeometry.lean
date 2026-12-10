module

public import Ununfoldability.Vertex.Minima.ExactResidualData
public import Ununfoldability.Vertex.Minima.SpatialPolygonData

@[expose] public section

noncomputable section

/-! The finite extra-pair cases interpreted on actual polygonal surfaces.
Every triangular hull, reference plane, and coefficient hypothesis in the
local residual lemmas is derived here from the selected complete model.
Uncompiled draft. -/

namespace Ununfoldability.Vertex.Minima

open Set

namespace ExactResidualData

theorem ExtraHullInput.region_subset (i : Fin 29) (a : Assignment)
    (h : ExtraHullInput i a) (R : SpatialPolygonData (entry i).incidence)
    (hreal : ∀ f, FaceModelRealized R.geometry f (selectedModel (table i) a f.val)) :
    ∀ f, R.geometry.region f ⊆ convexHull ℝ
      (R.geometry.vertex f '' (((extraHulls i).getD f.val []).toFinset : Set Nat)) := by
  intro f
  have hs := (hreal f).region_subset_hull (h.2 f).1 (R.face_hull f)
  simpa only [(h.2 f).2] using hs

theorem ExtraHullInput.triangle_hulls (i : Fin 29) (a : Assignment)
    (h : ExtraHullInput i a) (R : SpatialPolygonData (entry i).incidence)
    (hreal : ∀ f, FaceModelRealized R.geometry f (selectedModel (table i) a f.val))
    (hull : Fin (entry i).incidence.faces.length → Fin 3 → Nat)
    (hlabels : ∀ f, ((extraHulls i).getD f.val []).toFinset =
      {hull f 0, hull f 1, hull f 2})
    (hdistinct : ∀ f, hull f 0 ≠ hull f 1) :
    ∀ f, FaceTriangleHull R.geometry f (hull f 0) (hull f 1) (hull f 2) := by
  intro f
  exact (hreal f).triangleHull (h.2 f).1 (R.boundary f) (R.face_hull f)
    (hull f 0) (hull f 1) (hull f 2) (hdistinct f) ((h.2 f).2.trans (hlabels f))

end ExactResidualData

namespace ResidualQuadrilateral

theorem quad_extreme_of_selected (j : Fin 2)
    (R : SpatialPolygonData (entry j).incidence)
    (table : List (List Model)) (a : Assignment)
    (hreal : ∀ f, FaceModelRealized R.geometry f (selectedModel table a f.val))
    (hextreme : ∀ f, FaceModelHullExtreme R.geometry f (selectedModel table a f.val))
    (hcomplete : ∀ f : Fin (entry j).incidence.faces.length,
      CompleteHullModel ((entry j).incidence.faces.getD f.val []) (selectedModel table a f.val))
    (hhulls : ∀ f, (selectedModel table a f.val).hull.toFinset = generators j f) :
    ∀ k : Fin 4, quadPoints R.geometry k ∈
      (convexHull ℝ (Set.range (quadPoints R.geometry))).extremePoints ℝ := by
  have hlabels : generators j (source j) =
      (List.ofFn (quadLabels j)).toFinset := by
    fin_cases j <;> decide +kernel
  have himage : R.geometry.vertex (source j) ''
      (generators j (source j) : Set Nat) = Set.range (quadPoints R.geometry) := by
    rw [hlabels]
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hv)
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨quadLabels j k, List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨k, rfl⟩), rfl⟩
  intro k
  have hk : quadLabels j k ∈ (selectedModel table a (source j).val).hull := by
    apply List.mem_toFinset.mp
    rw [hhulls, hlabels]
    simp only [List.mem_toFinset, List.mem_ofFn]
    exact ⟨k, rfl⟩
  have he := hextreme (source j) (quadLabels j k) hk
  rw [(hreal (source j)).convexHull_eq (hcomplete (source j))
    (R.face_hull (source j)), hhulls, himage] at he
  exact he

end ResidualQuadrilateral

namespace ExactResidualData

local instance : NeZero (entry 25).incidence.faces.length := ⟨by decide +kernel⟩
local instance : NeZero (entry 26).incidence.faces.length := ⟨by decide +kernel⟩

/-- Every additional-pair refinement has a supported alternative. -/
theorem extra_supported (i : Fin 29) (a : Assignment)
    (R : SpatialPolygonData (entry i).incidence)
    (h : ExtraHullInput i a)
    (hreal : ∀ f, FaceModelRealized R.geometry f (selectedModel (table i) a f.val))
    (hextreme : ∀ f, FaceModelHullExtreme R.geometry f (selectedModel (table i) a f.val)) :
    ∃ w ∈ (entry i).alternatives, ∃ hf : w.extra.face < (entry i).incidence.faces.length,
      GeometricSupportPair R.geometry ⟨w.extra.face, hf⟩ w.extra.entry w.extra.exit := by
  have hcases : i = 0 ∨ i = 3 ∨ i = 5 ∨ i = 6 ∨ i = 18 ∨ i = 19 ∨
      i = 20 ∨ i = 22 ∨ i = 25 ∨ i = 26 ∨ i = 28 := by
    simp only [Fin.ext_iff]
    change i.val = 0 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 18 ∨
      i.val = 19 ∨ i.val = 20 ∨ i.val = 22 ∨ i.val = 25 ∨ i.val = 26 ∨ i.val = 28
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using h.1
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply ResidualTetrahedral.extra_supported 0 R.geometry R.boundary R.point R.chart
      R.chart_vertex R.point_injective R.full_span
    exact ExtraHullInput.triangle_hulls 0 a h R hreal
      (fun f v => ResidualTetrahedral.hull 0 f.val v.val)
      (by decide +kernel) (by decide +kernel)
  · apply ResidualTetrahedral.extra_supported 1 R.geometry R.boundary R.point R.chart
      R.chart_vertex R.point_injective R.full_span
    exact ExtraHullInput.triangle_hulls 3 a h R hreal
      (fun f v => ResidualTetrahedral.hull 1 f.val v.val)
      (by decide +kernel) (by decide +kernel)
  · apply ResidualTetrahedral.extra_supported 2 R.geometry R.boundary R.point R.chart
      R.chart_vertex R.point_injective R.full_span
    exact ExtraHullInput.triangle_hulls 5 a h R hreal
      (fun f v => ResidualTetrahedral.hull 2 f.val v.val)
      (by decide +kernel) (by decide +kernel)
  · apply ResidualQuadrilateral.extra_supported 0 R.geometry R.boundary R.point R.chart
      R.chart_vertex R.point_injective R.full_span
    · exact ExtraHullInput.region_subset 6 a h R hreal
    · exact ResidualQuadrilateral.quad_extreme_of_selected 0 R (table 6) a hreal hextreme
        (fun f => (h.2 f).1) (fun f => (h.2 f).2)
  · apply ResidualTetrahedral.extra_supported 3 R.geometry R.boundary R.point R.chart
      R.chart_vertex R.point_injective R.full_span
    exact ExtraHullInput.triangle_hulls 18 a h R hreal
      (fun f v => ResidualTetrahedral.hull 3 f.val v.val)
      (by decide +kernel) (by decide +kernel)
  · apply ResidualTetrahedral.extra_supported 4 R.geometry R.boundary R.point R.chart
      R.chart_vertex R.point_injective R.full_span
    exact ExtraHullInput.triangle_hulls 19 a h R hreal
      (fun f v => ResidualTetrahedral.hull 4 f.val v.val)
      (by decide +kernel) (by decide +kernel)
  · apply ResidualQuadrilateral.extra_supported 1 R.geometry R.boundary R.point R.chart
      R.chart_vertex R.point_injective R.full_span
    · exact ExtraHullInput.region_subset 20 a h R hreal
    · exact ResidualQuadrilateral.quad_extreme_of_selected 1 R (table 20) a hreal hextreme
        (fun f => (h.2 f).1) (fun f => (h.2 f).2)
  · apply Residual009.extra_supported R.geometry R.boundary R.point R.chart
      R.chart_injective R.chart_vertex R.point_injective R.full_span_fin
    exact ExtraHullInput.triangle_hulls 22 a h R hreal Residual009.hull
      (by decide +kernel) (by decide +kernel)
  · apply Residual033.extra_supported R.polygon R.point R.chart R.chart_vertex
      R.point_injective R.full_span_fin
    · exact ExtraHullInput.triangle_hulls 25 a h R hreal Residual033.hull
        (by decide +kernel) (by decide +kernel)
    · exact R.edge_intersection 7 4 (by decide) 1 8 (by decide)
        (by decide) (by decide) (by decide) (by decide)
  · apply Residual057.extra_supported R.polygon R.point R.chart R.chart_vertex
      R.point_injective R.full_span_fin
    · exact ExtraHullInput.triangle_hulls 26 a h R hreal Residual057.hull
        (by decide +kernel) (by decide +kernel)
    · exact R.edge_intersection 7 3 (by decide) 0 3 (by decide)
        (by decide) (by decide) (by decide) (by decide)
  · apply Residual068.extra_supported R.geometry R.boundary R.point R.chart
      R.chart_vertex R.full_span_fin
    exact ExtraHullInput.triangle_hulls 28 a h R hreal Residual068.hull
      (by decide +kernel) (by decide +kernel)

end ExactResidualData

end Ununfoldability.Vertex.Minima

end
