module

public import Ununfoldability.Vertex.SevenFacePolygons
public import Ununfoldability.Vertex.SevenFaceIntersections
public import Ununfoldability.Vertex.SevenFaceConnectivity

@[expose] public section

noncomputable section

/-!
# The explicit seven-face embedded polyhedral sphere

This assembles the independently proved polygon boundaries, spatial
isometries, exact common cells, graph connectivity, and radial sphere
homeomorphism.  Every geometric field is supplied by a theorem about the
ten displayed points and seven displayed regions.  No unfoldability or
surface-validity conclusion is assumed.  Uncompiled draft.
-/

namespace Ununfoldability.Vertex.SevenFace

open Set

def surface : PolyhedralSurface where
  incidence := surfaceIncidence
  incidence_wellFormed := surfaceIncidence_wellFormed
  graph_threeConnected := surfaceIncidence_threeConnected
  polygon := surfacePolygon
  point := surfacePoint
  point_injective := surfacePoint_injective
  full_span := surfacePoint_full_span
  chart := surfaceChart
  chart_isometric := surfaceChart_isometric
  chart_vertex := by
    intro f v hv
    simpa only [surfacePolygon_vertex] using surfaceChart_vertex f v hv
  pair_intersection := by
    intro f g hfg
    simpa only [surfacePolygon_region] using surfaceChart_pair_intersection f g hfg
  sphere := by
    have h : (⋃ f : Fin 7, surfaceChart f '' (surfacePolygon f).region) =
        ⋃ f : Fin 7, surfaceChart f '' planarRegion f := by
      simp only [surfacePolygon_region]
    exact ⟨(Homeomorph.setCongr h).trans surfaceChart_sphere⟩
  rotations := surfaceRotations
  rotations_valid := surfaceRotations_valid

@[simp] theorem surface_faces : surface.incidence.faces.length = 7 := rfl

@[simp] theorem surface_vertices : surface.incidence.vertices = 10 := rfl

@[simp] theorem surface_edges : surface.incidence.edges.length = 15 := rfl

@[simp] theorem surface_geometry_region (f : Fin 7) :
    surface.geometry.region f = planarRegion f := surfacePolygon_region f

@[simp] theorem surface_geometry_vertex (f : Fin 7) (v : Nat) :
    surface.geometry.vertex f v = faceVertex f v := surfacePolygon_vertex f v

theorem surface_carrier_spherical : Nonempty (↥surface.carrier ≃ₜ ↥standardSphere) :=
  surface.spherical_carrier

end Ununfoldability.Vertex.SevenFace

end
