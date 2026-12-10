module

public import Ununfoldability.Vertex.VertexUnfolding
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

noncomputable section

/-!
# Actual edge layouts and the spanning-tree reduction

The source faces belong to the existing embedded `PolyhedralSurface` model.
Every face is placed by an arbitrary Euclidean rigid map. Connectivity is
through whole original edges, and distinct face interiors must be disjoint.
Unrelated boundary contacts are permitted. No vertex-only connections,
catalogue coverage assumptions, or minimum theorem are built into the model.

Restricting a layout to a connected subgraph keeps every placed face unchanged.
Mathlib's spanning-tree theorem therefore reduces existence to tree layouts.
This does not assert that the planar boundary is injectively embedded.

All declarations in this module are uncompiled drafts.
-/

namespace Ununfoldability.Edge

open Set Ununfoldability.Vertex

/-- The labels of the actual intact original faces. -/
abbrev SurfaceFace (S : PolyhedralSurface) := Fin S.incidence.faces.length

/-- Convexity is a property of the actual filled polygonal regions. -/
def ConvexFaced (S : PolyhedralSurface) : Prop :=
  ∀ f : SurfaceFace S, Convex ℝ (S.polygon f).region

/-- The original dual graph, defined from actual common boundary edges. -/
def originalDual (S : PolyhedralSurface) : SimpleGraph (SurfaceFace S) :=
  SimpleGraph.fromRel fun f g =>
    ∃ e : S.CommonEdge, e.first = f ∧ e.second = g

/-- Agreement at every point of one whole original edge. -/
def AgreesAlong (S : PolyhedralSurface)
    (place : SurfaceFace S → Plane → Plane) (e : S.CommonEdge) : Prop :=
  ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 →
    place e.first (AffineMap.lineMap ((S.polygon e.first).vertex e.start)
      ((S.polygon e.first).vertex e.finish) t) =
    place e.second (AffineMap.lineMap ((S.polygon e.second).vertex e.start)
      ((S.polygon e.second).vertex e.finish) t)

/-- For rigid maps, matching both original endpoints matches the whole edge. -/
theorem agreesAlong_of_endpoints (S : PolyhedralSurface)
    (place : SurfaceFace S → Plane → Plane)
    (rigid : ∀ f p q, euclideanSq (place f p) (place f q) = euclideanSq p q)
    (e : S.CommonEdge)
    (hstart : place e.first ((S.polygon e.first).vertex e.start) =
      place e.second ((S.polygon e.second).vertex e.start))
    (hfinish : place e.first ((S.polygon e.first).vertex e.finish) =
      place e.second ((S.polygon e.second).vertex e.finish)) :
    AgreesAlong S place e := by
  intro t _ht
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module,
    euclideanSq_preserving_combo (place e.first) (rigid e.first)
      (1 - t) t (by ring),
    euclideanSq_preserving_combo (place e.second) (rigid e.second)
      (1 - t) t (by ring), hstart, hfinish]

/-- An edge-connected, nonoverlapping placement of every intact original face.
The graph may contain cycles. Its adjacency must be realized by original
whole-edge hinges; accidental contacts in the plane do not create adjacency. -/
structure EdgeLayout (S : PolyhedralSurface) where
  graph : SimpleGraph (SurfaceFace S)
  place : SurfaceFace S → Plane → Plane
  rigid : ∀ f p q, euclideanSq (place f p) (place f q) = euclideanSq p q
  hinges : ∀ {f g}, graph.Adj f g →
    ∃ e : S.CommonEdge, e.first = f ∧ e.second = g ∧ AgreesAlong S place e
  connected : graph.Connected
  interiors_disjoint : ∀ f g, f ≠ g →
    Disjoint (interior (place f '' (S.polygon f).region))
      (interior (place g '' (S.polygon g).region))

/-- This predicate does not assume that the original faces are convex. -/
def HasEdgeUnfolding (S : PolyhedralSurface) : Prop := Nonempty (EdgeLayout S)

/-- The same layout convention, with a tree of retained original edges. -/
def HasTreeEdgeUnfolding (S : PolyhedralSurface) : Prop :=
  ∃ U : EdgeLayout S, U.graph.IsTree

namespace EdgeLayout

variable {S : PolyhedralSurface} (U : EdgeLayout S)

theorem graph_le_originalDual : U.graph ≤ originalDual S := by
  intro f g hfg
  obtain ⟨e, hf, hg, _⟩ := U.hinges hfg
  refine ⟨?_, Or.inl ⟨e, hf, hg⟩⟩
  intro h
  exact e.distinct (hf.trans (h.trans hg.symm))

theorem continuous_place (f : SurfaceFace S) : Continuous (U.place f) :=
  continuous_of_euclideanRigid (U.place f) (U.rigid f)

/-- Cutting additional hinges preserves the layout whenever the remaining
whole-edge graph stays connected. No face position or shape changes. -/
def restrict (G : SimpleGraph (SurfaceFace S)) (hG : G ≤ U.graph)
    (hconnected : G.Connected) : EdgeLayout S where
  graph := G
  place := U.place
  rigid := U.rigid
  hinges h := U.hinges (hG h)
  connected := hconnected
  interiors_disjoint := U.interiors_disjoint

@[simp] theorem restrict_graph (G : SimpleGraph (SurfaceFace S))
    (hG : G ≤ U.graph) (hc : G.Connected) :
    (U.restrict G hG hc).graph = G := rfl

@[simp] theorem restrict_place (G : SimpleGraph (SurfaceFace S))
    (hG : G ≤ U.graph) (hc : G.Connected) :
    (U.restrict G hG hc).place = U.place := rfl

/-- Any broad edge layout has a tree restriction with identical face images. -/
theorem exists_tree_restriction :
    ∃ T : EdgeLayout S, T.graph.IsTree ∧ T.graph ≤ U.graph ∧ T.place = U.place := by
  obtain ⟨G, hG, htree⟩ := U.connected.exists_isTree_le
  exact ⟨U.restrict G hG htree.connected, htree, hG, rfl⟩

end EdgeLayout

/-- A hole-bearing edge-connected layout and a tree layout are equivalent
for the convention that permits boundary contacts and forbids interior overlap.
This theorem makes no assertion that the resulting boundary is a simple curve. -/
theorem hasEdgeUnfolding_iff_hasTreeEdgeUnfolding (S : PolyhedralSurface) :
    HasEdgeUnfolding S ↔ HasTreeEdgeUnfolding S := by
  constructor
  · rintro ⟨U⟩
    obtain ⟨T, htree, _, _⟩ := U.exists_tree_restriction
    exact ⟨T, htree⟩
  · rintro ⟨U, _⟩
    exact ⟨U⟩

/-- The face-bounded search has at most twelve vertices and eighteen edges.
This is only an arithmetic bound, not a geometric unfoldability result. -/
theorem counts_of_faces_le_eight (S : PolyhedralSurface)
    (hf : S.incidence.faces.length ≤ 8) :
    S.incidence.vertices ≤ 12 ∧ S.incidence.edges.length ≤ 18 := by
  have hv := S.counts.vertices_le_twice_faces_sub_four
  change S.incidence.vertices + 4 ≤ 2 * S.incidence.faces.length at hv
  have he := S.incidence_wellFormed.euler
  omega

/-- The vertex-bounded search has at most fifteen edges and ten faces. -/
theorem counts_of_vertices_le_seven (S : PolyhedralSurface)
    (hv : S.incidence.vertices ≤ 7) :
    S.incidence.edges.length ≤ 15 ∧ S.incidence.faces.length ≤ 10 := by
  have hs := S.counts.faceExcess_add_three_faces
  change S.counts.faceExcess + 3 * S.incidence.faces.length =
    2 * S.incidence.edges.length at hs
  have he := S.incidence_wellFormed.euler
  omega

/-- The current face-bound target is seven faces, after the eight-face
obstructions. This arithmetic theorem does not assert unfoldability. -/
theorem counts_of_faces_le_seven (S : PolyhedralSurface)
    (hf : S.incidence.faces.length ≤ 7) :
    S.incidence.vertices ≤ 10 ∧ S.incidence.edges.length ≤ 15 := by
  have hv := S.counts.vertices_le_twice_faces_sub_four
  change S.incidence.vertices + 4 ≤ 2 * S.incidence.faces.length at hv
  have he := S.incidence_wellFormed.euler
  omega

/-- The current vertex-bound target has at most twelve edges and eight faces. -/
theorem counts_of_vertices_le_six (S : PolyhedralSurface)
    (hv : S.incidence.vertices ≤ 6) :
    S.incidence.edges.length ≤ 12 ∧ S.incidence.faces.length ≤ 8 := by
  have hs := S.counts.faceExcess_add_three_faces
  change S.counts.faceExcess + 3 * S.incidence.faces.length =
    2 * S.incidence.edges.length at hs
  have he := S.incidence_wellFormed.euler
  omega

/-- If the lower-bound targets matching the seven-vertex, eight-face
example are eventually proved, Euler supplies the thirteen-edge bound.
Both geometric minimum premises remain explicit and unproved here. -/
theorem thirteen_le_edges_of_vertex_face_bounds (S : PolyhedralSurface)
    (hv : 7 ≤ S.incidence.vertices) (hf : 8 ≤ S.incidence.faces.length) :
    13 ≤ S.incidence.edges.length := by
  have he := S.incidence_wellFormed.euler
  omega

/-- If both proposed vertex and face lower bounds are established, the
edge lower bound follows from Euler. Neither premise is proved here. -/
theorem fifteen_le_edges_of_vertex_face_bounds (S : PolyhedralSurface)
    (hv : 8 ≤ S.incidence.vertices) (hf : 9 ≤ S.incidence.faces.length) :
    15 ≤ S.incidence.edges.length := by
  have he := S.incidence_wellFormed.euler
  omega

end Ununfoldability.Edge

end
