module

public import Ununfoldability.Vertex.Minimum

public section

/-! Separate vertex-minimum proof entry points. These source drafts have
not been compiled or submitted to a kernel/comparator verification pass. -/

namespace UnunfoldabilityVertexChallenge

open Ununfoldability.Vertex

theorem smallSurfaceVertexUnfolding (S : PolyhedralSurface)
    (h : S.incidence.vertices ≤ 9) : HasVertexUnfolding S :=
  unfolds_of_vertices_le_nine S h

theorem vertexMinimum : IsLeast vertexObstructionOrders 10 := vertex_minimum

theorem edgeMinimum : IsLeast edgeObstructionOrders 15 := edge_minimum

theorem faceMinimum : IsLeast faceObstructionOrders 7 := face_minimum

theorem sharpMinima :
    IsLeast vertexObstructionOrders 10 ∧
      IsLeast edgeObstructionOrders 15 ∧ IsLeast faceObstructionOrders 7 := sharp_minima

theorem sharpExample :
    ∃ S : PolyhedralSurface,
      S.incidence.vertices = 10 ∧ S.incidence.edges.length = 15 ∧
      S.incidence.faces.length = 7 ∧ ¬ HasVertexUnfolding S :=
  exists_sharp_ununfoldable_surface

end UnunfoldabilityVertexChallenge
