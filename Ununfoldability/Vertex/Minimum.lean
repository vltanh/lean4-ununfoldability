module

public import Ununfoldability.Vertex.Minima.CensusCompleteness
public import Ununfoldability.Vertex.Minima.CatalogueGeometry
public import Ununfoldability.Vertex.SurfaceReindexingUnfolding
public import Ununfoldability.Vertex.SevenFaceUnunfoldable

@[expose] public section

noncomputable section

/-!
# Sharp vertex-ununfoldability minima

For embedded polyhedral spheres in the explicit `PolyhedralSurface`
model, every surface with at most nine original vertices has a vertex
unfolding. The seven-face example attains ten vertices, fifteen edges,
and seven faces and has no vertex unfolding. Thus all three minima are
sharp in the same class. Concave faces and marked flat corners are allowed.

The unfolding predicate permits arbitrary noncrossing partitions of
original corners and retained whole original edges. Positive witnesses
use the connected quotient of the intact original face regions.

Every census, model-selection, residual, and relabeling argument is
composed below. These are uncompiled proof drafts; no Lean kernel check,
elaboration, compilation, build, or axiom audit has been run for this work.
-/

namespace Ununfoldability.Vertex

open Minima

/-- The unrestricted lower-bound theorem for the stated surface class.
No catalogue membership, hull model, geometric residual, or supported
trail is supplied as a hypothesis. -/
theorem unfolds_of_vertices_le_nine (S : PolyhedralSurface)
    (h9 : S.incidence.vertices ≤ 9) : HasVertexUnfolding S := by
  obtain ⟨e, he, hiso⟩ := surface_cell_census S h9
  obtain ⟨rotations, hrotations⟩ := SupportCatalogue.entries_noncrossing e he
  have hr : IsRotationSystem e.incidence rotations :=
    ((checkNoncrossingWitnesses_iff e.incidence rotations e.trails).mp hrotations).1
  obtain ⟨T, hT, ⟨hreindex⟩⟩ := exists_surface_reindexing S e.incidence
    (SupportCatalogue.entries_wellFormed e he) rotations hr hiso
  exact hreindex.hasVertexUnfolding (catalogue_surface_hasVertexUnfolding e he T hT)

theorem ten_le_vertices (S : PolyhedralSurface) (h : ¬ HasVertexUnfolding S) :
    10 ≤ S.incidence.vertices := by
  by_contra hn
  exact h (unfolds_of_vertices_le_nine S (by omega))

theorem fifteen_le_edges (S : PolyhedralSurface) (h : ¬ HasVertexUnfolding S) :
    15 ≤ S.incidence.edges.length :=
  S.counts.fifteen_le_edges (ten_le_vertices S h)

theorem seven_le_faces (S : PolyhedralSurface) (h : ¬ HasVertexUnfolding S) :
    7 ≤ S.incidence.faces.length := by
  have hv := ten_le_vertices S h
  have hf := S.counts.vertices_le_twice_faces_sub_four
  change S.incidence.vertices + 4 ≤ 2 * S.incidence.faces.length at hf
  omega

theorem unfolds_of_edges_le_fourteen (S : PolyhedralSurface)
    (he : S.incidence.edges.length ≤ 14) : HasVertexUnfolding S := by
  apply unfolds_of_vertices_le_nine
  have hd := S.counts.three_vertices_le_twice_edges
  change 3 * S.incidence.vertices ≤ 2 * S.incidence.edges.length at hd
  omega

theorem unfolds_of_faces_le_six (S : PolyhedralSurface)
    (hf : S.incidence.faces.length ≤ 6) : HasVertexUnfolding S := by
  apply unfolds_of_vertices_le_nine
  have hd := S.counts.vertices_le_twice_faces_sub_four
  change S.incidence.vertices + 4 ≤ 2 * S.incidence.faces.length at hd
  omega

/-- One actual spherical surface attains all three bounds simultaneously. -/
theorem exists_sharp_ununfoldable_surface :
    ∃ S : PolyhedralSurface,
      S.incidence.vertices = 10 ∧ S.incidence.edges.length = 15 ∧
      S.incidence.faces.length = 7 ∧ ¬ HasVertexUnfolding S :=
  ⟨SevenFace.surface, SevenFace.surface_vertices, SevenFace.surface_edges,
    SevenFace.surface_faces, SevenFace.surface_has_no_vertex_unfolding⟩

def vertexObstructionOrders : Set Nat :=
  {n | ∃ S : PolyhedralSurface, ¬ HasVertexUnfolding S ∧ S.incidence.vertices = n}

def edgeObstructionOrders : Set Nat :=
  {n | ∃ S : PolyhedralSurface, ¬ HasVertexUnfolding S ∧ S.incidence.edges.length = n}

def faceObstructionOrders : Set Nat :=
  {n | ∃ S : PolyhedralSurface, ¬ HasVertexUnfolding S ∧ S.incidence.faces.length = n}

theorem vertex_minimum : IsLeast vertexObstructionOrders 10 := by
  refine ⟨⟨SevenFace.surface, SevenFace.surface_has_no_vertex_unfolding,
    SevenFace.surface_vertices⟩, ?_⟩
  rintro n ⟨S, hS, rfl⟩
  exact ten_le_vertices S hS

theorem edge_minimum : IsLeast edgeObstructionOrders 15 := by
  refine ⟨⟨SevenFace.surface, SevenFace.surface_has_no_vertex_unfolding,
    SevenFace.surface_edges⟩, ?_⟩
  rintro n ⟨S, hS, rfl⟩
  exact fifteen_le_edges S hS

theorem face_minimum : IsLeast faceObstructionOrders 7 := by
  refine ⟨⟨SevenFace.surface, SevenFace.surface_has_no_vertex_unfolding,
    SevenFace.surface_faces⟩, ?_⟩
  rintro n ⟨S, hS, rfl⟩
  exact seven_le_faces S hS

/-- The full minimum theorem, with all three least-value statements. -/
theorem sharp_minima :
    IsLeast vertexObstructionOrders 10 ∧
      IsLeast edgeObstructionOrders 15 ∧ IsLeast faceObstructionOrders 7 :=
  ⟨vertex_minimum, edge_minimum, face_minimum⟩

theorem seven_face_equality_case (S : PolyhedralSurface)
    (h : ¬ HasVertexUnfolding S) (hf : S.incidence.faces.length = 7) :
    S.incidence.vertices = 10 ∧ S.incidence.edges.length = 15 ∧
      ∀ v, S.counts.vertexDegree v = 3 :=
  S.counts.counts_of_seven_faces (ten_le_vertices S h) hf

theorem fifteen_edge_equality_case (S : PolyhedralSurface)
    (h : ¬ HasVertexUnfolding S) (he : S.incidence.edges.length = 15) :
    S.incidence.vertices = 10 ∧ S.incidence.faces.length = 7 ∧
      ∀ v, S.counts.vertexDegree v = 3 :=
  S.counts.counts_of_fifteen_edges (ten_le_vertices S h) he

end Ununfoldability.Vertex

end
