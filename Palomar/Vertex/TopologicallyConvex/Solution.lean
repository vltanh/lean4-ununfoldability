module

public import Ununfoldability.Vertex.Minimum

public section

/-! Proof entry points for the sharp size minima for vertex ununfoldability. -/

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

theorem cubicEqualityCase (S : PolyhedralSurface) (h : ¬ HasVertexUnfolding S)
    (hsize : S.incidence.faces.length = 7 ∨ S.incidence.edges.length = 15) :
    S.incidence.vertices = 10 ∧ S.incidence.edges.length = 15 ∧ S.incidence.faces.length = 7 ∧
      ∀ v : Fin S.incidence.vertices, Minima.degree S.incidence v = 3 := by
  rcases hsize with hfaces | hedges
  · obtain ⟨hv, he, hd⟩ := seven_face_equality_case S h hfaces
    exact ⟨hv, he, hfaces, hd⟩
  · obtain ⟨hv, hf, hd⟩ := fifteen_edge_equality_case S h hedges
    exact ⟨hv, hedges, hf, hd⟩

end UnunfoldabilityVertexChallenge
