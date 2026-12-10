module

public import Ununfoldability.Vertex.Minima.ResidualPolygonGeometry
public import Ununfoldability.Vertex.Minima.RealizedHulls

@[expose] public section

noncomputable section

/-! The geometric part of an actual surface, indexed by its incidence.
This record is used only to transport the existing geometric lemmas
through a finite case split. Every field is obtained from PolyhedralSurface;
no support, exclusion, census, or unfoldability conclusion is a field.
Uncompiled draft. -/

namespace Ununfoldability.Vertex.Minima

open Set

structure SpatialPolygonData (g : Incidence) where
  polygon : (f : Fin g.faces.length) → PolygonRegion (g.faces.getD f.val [])
  point : Nat → Space
  chart : Fin g.faces.length → Plane →ᵃ[ℝ] Space
  point_injective : Set.InjOn point (Finset.range g.vertices : Set Nat)
  full_span : affineSpan ℝ (point '' (Finset.range g.vertices : Set Nat)) = ⊤
  chart_injective : ∀ f, Function.Injective (chart f)
  chart_vertex : ∀ f v, v ∈ g.faces.getD f.val [] →
    chart f ((polygon f).vertex v) = point v
  edge_intersection : ∀ f h : Fin g.faces.length, f ≠ h →
    ∀ v w : Nat, v ≠ w →
      v ∈ g.faces.getD f.val [] → w ∈ g.faces.getD f.val [] →
      v ∈ g.faces.getD h.val [] → w ∈ g.faces.getD h.val [] →
      chart f '' (polygon f).region ∩ chart h '' (polygon h).region ⊆
        segment ℝ (point v) (point w)

namespace SpatialPolygonData

def cast {g h : Incidence} (heq : g = h) (R : SpatialPolygonData g) :
    SpatialPolygonData h := heq ▸ R

def geometry {g : Incidence} (R : SpatialPolygonData g) : FaceGeometry g :=
  geometryOfPolygons R.polygon

theorem cast_realized {g h : Incidence} (heq : g = h) (R : SpatialPolygonData g)
    (table : List (List Model)) (a : Assignment)
    (hm : ∀ f, FaceModelRealized R.geometry f (selectedModel table a f.val)) :
    ∀ f, FaceModelRealized (R.cast heq).geometry f (selectedModel table a f.val) := by
  cases heq
  exact hm

theorem cast_extreme {g h : Incidence} (heq : g = h) (R : SpatialPolygonData g)
    (table : List (List Model)) (a : Assignment)
    (hm : ∀ f, FaceModelHullExtreme R.geometry f (selectedModel table a f.val)) :
    ∀ f, FaceModelHullExtreme (R.cast heq).geometry f (selectedModel table a f.val) := by
  cases heq
  exact hm

theorem boundary {g : Incidence} (R : SpatialPolygonData g) (f : Fin g.faces.length) :
    SimplePolygonBoundary (g.faces.getD f.val []) (R.geometry.vertex f) :=
  (R.polygon f).simple_boundary

theorem face_hull {g : Incidence} (R : SpatialPolygonData g) (f : Fin g.faces.length) :
    R.geometry.region f ⊆ convexHull ℝ (faceVertices R.geometry f : Set Plane) := by
  rw [faceVertices_eq_image]
  exact (R.polygon f).hull_containment

theorem full_span_fin {g : Incidence} (R : SpatialPolygonData g) :
    affineSpan ℝ (Set.range (fun i : Fin g.vertices => R.point i.val)) = ⊤ := by
  rw [point_fin_range]
  exact R.full_span

def ofSurface (S : PolyhedralSurface) : SpatialPolygonData S.incidence where
  polygon := S.polygon
  point := S.point
  chart := S.chart
  point_injective := S.point_injective
  full_span := S.full_span
  chart_injective := S.chart_injective
  chart_vertex := S.chart_vertex
  edge_intersection := surface_intersection_subset_common_edge S

@[simp] theorem ofSurface_geometry (S : PolyhedralSurface) :
    (ofSurface S).geometry = S.geometry := rfl

end SpatialPolygonData

end Ununfoldability.Vertex.Minima

end
