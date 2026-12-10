module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.List.GetD
public import Mathlib.Topology.Constructions

@[expose] public section

noncomputable section

/-!
# Sharp size minima for vertex-ununfoldable polyhedra

The surfaces are embedded polyhedral spheres with a simple, three-connected
original graph and positive-area polygonal faces. Each polygon has a simple
boundary, may be concave, and may have marked straight corners. Affine
isometric charts give the spatial faces, which intersect in their common
original cells. The original incidence data obey the Euler and degree-sum
identities and specify the cyclic links.

A vertex unfolding keeps each original polygon intact. It chooses a
noncrossing partition of the original corners and may retain whole original
edges when both pairs of endpoint corners are identified. The resulting
quotient is connected and admits rigid planar face placements agreeing at
every retained corner with pairwise disjoint face interiors.

Every surface in this model with at most nine vertices unfolds. The least
vertex, edge, and face counts of the obstructions are ten, fifteen, and
seven. One surface attains all the minima. Obstructions with fifteen edges
or seven faces have degree three at every original vertex.
-/

namespace Ununfoldability.Vertex.Minima

abbrev Pair := Nat × Nat
abbrev Assignment := List Nat

def orderedPair (a b : Nat) : Pair := (min a b, max a b)

structure Incidence where
  vertices : Nat
  faces : List (List Nat)
  edges : List Pair
  deriving DecidableEq, Inhabited, Repr

def degree (g : Incidence) (v : Nat) : Nat :=
  (g.edges.filter fun p => p.1 == v || p.2 == v).length

abbrev Space := Fin 3 → ℝ

def boundaryEdge (cycle : List Nat) (u v : Nat) : Bool :=
  (List.range cycle.length).any fun i =>
    let a := cycle.getD i 0
    let b := cycle.getD ((i + 1) % cycle.length) 0
    (a == u && b == v) || (a == v && b == u)

namespace Incidence

def boundaryEdges (cycle : List Nat) : List Pair :=
  (List.range cycle.length).map fun i =>
    orderedPair (cycle.getD i 0)
      (cycle.getD ((i + 1) % cycle.length) 0)

def allBoundaryEdges (g : Incidence) : List Pair :=
  g.faces.flatMap boundaryEdges

def commonVertices (first second : List Nat) : List Nat :=
  first.filter second.contains

def FacePairValid (first second : List Nat) : Prop :=
  let common := commonVertices first second
  common.length ≤ 2 ∧
    (common.length = 2 →
      let edge := orderedPair (common.getD 0 0) (common.getD 1 0)
      edge ∈ boundaryEdges first ∧ edge ∈ boundaryEdges second)

def WellFormed (g : Incidence) : Prop :=
  (∀ cycle ∈ g.faces,
    3 ≤ cycle.length ∧ cycle.Nodup ∧ ∀ v ∈ cycle, v < g.vertices) ∧
  g.edges.Nodup ∧
  (∀ edge ∈ g.edges, edge.1 < edge.2 ∧ edge.2 < g.vertices) ∧
  (∀ edge ∈ allBoundaryEdges g, edge ∈ g.edges) ∧
  (∀ edge ∈ g.edges, (allBoundaryEdges g).count edge = 2) ∧
  (∀ v : Fin g.vertices, 3 ≤ degree g v) ∧
  g.vertices + g.faces.length = g.edges.length + 2 ∧
  ((List.range g.vertices).map (degree g)).sum = 2 * g.edges.length ∧
  (g.faces.map List.length).sum = 2 * g.edges.length ∧
  (∀ f h : Fin g.faces.length, f.val < h.val →
    FacePairValid (g.faces.getD f []) (g.faces.getD h []))

end Incidence

abbrev VertexRotations := List (List Nat)

def incidentFaces (g : Incidence) (v : Nat) : List Nat :=
  (List.range g.faces.length).filter fun f => (g.faces.getD f []).contains v

def SharesBoundaryEdgeAt (g : Incidence) (v f h : Nat) : Prop :=
  ∃ w ∈ List.range g.vertices, w ≠ v ∧
    orderedPair v w ∈ Incidence.boundaryEdges (g.faces.getD f []) ∧
    orderedPair v w ∈ Incidence.boundaryEdges (g.faces.getD h [])

def IsVertexRotation (g : Incidence) (v : Nat) (rotation : List Nat) : Prop :=
  v < g.vertices ∧ 3 ≤ rotation.length ∧ rotation.Nodup ∧
  rotation.Perm (incidentFaces g v) ∧
  (∀ f ∈ incidentFaces g v, ∀ h ∈ incidentFaces g v, f ≠ h →
    (orderedPair f h ∈ Incidence.boundaryEdges rotation ↔
      SharesBoundaryEdgeAt g v f h))

def IsRotationSystem (g : Incidence) (rotations : VertexRotations) : Prop :=
  rotations.length = g.vertices ∧
    ∀ v ∈ List.range g.vertices, IsVertexRotation g v (rotations.getD v [])

def PositionsAlternate (a b c d : Nat) : Prop :=
  (min a b < min c d ∧ min c d < max a b ∧ max a b < max c d) ∨
  (min c d < min a b ∧ min a b < max c d ∧ max c d < max a b)

def ChordsInterlace (rotation : List Nat) (first second : Pair) : Prop :=
  PositionsAlternate (rotation.idxOf first.1) (rotation.idxOf first.2)
    (rotation.idxOf second.1) (rotation.idxOf second.2)

end Ununfoldability.Vertex.Minima

namespace Ununfoldability.Vertex

open Set Topology Minima
open scoped BigOperators

abbrev Plane := ℝ × ℝ

def euclideanSq (p q : Plane) : ℝ :=
  (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2

def polygonEdge (cycle : List Nat) (point : Nat → Plane) (i : Nat) : Set Plane :=
  segment ℝ (point (cycle.getD i 0))
    (point (cycle.getD ((i + 1) % cycle.length) 0))

def polygonBoundary (cycle : List Nat) (point : Nat → Plane) : Set Plane :=
  {p | ∃ i < cycle.length, p ∈ polygonEdge cycle point i}

structure SimplePolygonBoundary (cycle : List Nat) (point : Nat → Plane) : Prop where
  length_ge_three : 3 ≤ cycle.length
  cycle_nodup : cycle.Nodup
  vertex_inj : Set.InjOn point (cycle.toFinset : Set Nat)
  edge_meet : ∀ i < cycle.length, ∀ j < cycle.length, i ≠ j →
    ∀ p, p ∈ polygonEdge cycle point i → p ∈ polygonEdge cycle point j →
      p = point (cycle.getD i 0) ∨
        p = point (cycle.getD ((i + 1) % cycle.length) 0)

theorem polygon_getD_mem (cycle : List Nat) (i : Nat) (hi : i < cycle.length) :
    cycle.getD i 0 ∈ cycle := by
  rw [List.getD_eq_getElem cycle 0 hi]
  exact List.getElem_mem hi

theorem vertex_mem_polygonBoundary {cycle : List Nat} {point : Nat → Plane}
    {v : Nat} (hv : v ∈ cycle) : point v ∈ polygonBoundary cycle point := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hv
  have hget : cycle.getD i.val 0 = v := (List.getD_eq_get cycle 0 i).trans hi
  refine ⟨i.val, i.isLt, ?_⟩
  unfold polygonEdge
  rw [hget]
  exact left_mem_segment ℝ _ _

theorem boundaryEdge_true_iff (cycle : List Nat) (u v : Nat) :
    Minima.boundaryEdge cycle u v = true ↔
      ∃ i < cycle.length,
        (cycle.getD i 0 = u ∧ cycle.getD ((i + 1) % cycle.length) 0 = v) ∨
        (cycle.getD i 0 = v ∧ cycle.getD ((i + 1) % cycle.length) 0 = u) := by
  simp [Minima.boundaryEdge, List.any_eq_true]

structure PolygonRegion (cycle : List Nat) where
  region : Set Plane
  vertex : Nat → Plane
  simple_boundary : SimplePolygonBoundary cycle vertex
  interior_connected : IsConnected (interior region)
  closure_interior : closure (interior region) = region
  frontier_eq : frontier region = polygonBoundary cycle vertex
  hull_containment : region ⊆ convexHull ℝ (vertex '' (cycle.toFinset : Set Nat))

namespace PolygonRegion

variable {cycle : List Nat} (P : PolygonRegion cycle)

theorem isClosed : IsClosed P.region := by
  rw [← P.closure_interior]
  exact isClosed_closure

theorem vertex_mem_frontier (v : Nat) (hv : v ∈ cycle) :
    P.vertex v ∈ frontier P.region := by
  rw [P.frontier_eq]
  exact vertex_mem_polygonBoundary hv

theorem vertex_mem (v : Nat) (hv : v ∈ cycle) : P.vertex v ∈ P.region :=
  P.isClosed.frontier_subset (P.vertex_mem_frontier v hv)

theorem edge_subset_frontier (i : Nat) (hi : i < cycle.length) :
    polygonEdge cycle P.vertex i ⊆ frontier P.region := by
  intro p hp
  rw [P.frontier_eq]
  exact ⟨i, hi, hp⟩

theorem boundary_segment_subset_frontier (u w : Nat)
    (hedge : Minima.boundaryEdge cycle u w = true) :
    segment ℝ (P.vertex u) (P.vertex w) ⊆ frontier P.region := by
  obtain ⟨i, hi, hends⟩ := (boundaryEdge_true_iff cycle u w).mp hedge
  rcases hends with ⟨hu, hw⟩ | ⟨hw, hu⟩
  · simpa only [polygonEdge, hu, hw] using P.edge_subset_frontier i hi
  · simpa only [polygonEdge, hu, hw, segment_symm ℝ (P.vertex w) (P.vertex u)] using
      P.edge_subset_frontier i hi

end PolygonRegion

def spatialEuclideanSq (p q : Space) : ℝ := ∑ i, (q i - p i) ^ 2

def standardSphere : Set Space := {p | ∑ i, p i ^ 2 = 1}

def adjacentAway (g : Incidence) (removed : Finset Nat) (u v : Nat) : Prop :=
  u < g.vertices ∧ v < g.vertices ∧ u ∉ removed ∧ v ∉ removed ∧
    orderedPair u v ∈ g.edges

def ThreeConnected (g : Incidence) : Prop :=
  4 ≤ g.vertices ∧ ∀ removed : Finset Nat, removed.card ≤ 2 →
    ∀ u, u < g.vertices → u ∉ removed →
    ∀ v, v < g.vertices → v ∉ removed →
      Relation.ReflTransGen (adjacentAway g removed) u v

def commonSpatialCell (g : Incidence) (point : Nat → Space)
    (f h : Fin g.faces.length) : Set Space :=
  convexHull ℝ (point ''
    ((Incidence.commonVertices (g.faces.getD f.val [])
      (g.faces.getD h.val [])).toFinset : Set Nat))

structure PolyhedralSurface where
  incidence : Incidence
  incidence_wellFormed : incidence.WellFormed
  graph_threeConnected : ThreeConnected incidence
  polygon : (f : Fin incidence.faces.length) →
    PolygonRegion (incidence.faces.getD f.val [])
  point : Nat → Space
  point_injective : Set.InjOn point (Finset.range incidence.vertices : Set Nat)
  full_span : affineSpan ℝ (point '' (Finset.range incidence.vertices : Set Nat)) = ⊤
  chart : Fin incidence.faces.length → Plane →ᵃ[ℝ] Space
  chart_isometric : ∀ f p q,
    spatialEuclideanSq (chart f p) (chart f q) = euclideanSq p q
  chart_vertex : ∀ f v, v ∈ incidence.faces.getD f.val [] →
    chart f ((polygon f).vertex v) = point v
  pair_intersection : ∀ f h, f ≠ h →
    (chart f '' (polygon f).region) ∩ (chart h '' (polygon h).region) =
      commonSpatialCell incidence point f h
  sphere : Nonempty
    (↥(⋃ f, chart f '' (polygon f).region) ≃ₜ ↥standardSphere)
  rotations : VertexRotations
  rotations_valid : IsRotationSystem incidence rotations

namespace PolyhedralSurface

variable (S : PolyhedralSurface)

structure Corner where
  face : Fin S.incidence.faces.length
  vertex : Nat
  on_face : vertex ∈ S.incidence.faces.getD face.val []

def Corner.chord {S : PolyhedralSurface} (c d : S.Corner) : Pair := orderedPair c.face.val d.face.val

abbrev FacePoint := Σ f : Fin S.incidence.faces.length, (S.polygon f).region

def Corner.facePoint {S : PolyhedralSurface} (c : S.Corner) : S.FacePoint :=
  ⟨c.face, (S.polygon c.face).vertex c.vertex,
    (S.polygon c.face).vertex_mem c.vertex c.on_face⟩

theorem boundaryEdge_endpoints_mem {cycle : List Nat} {u v : Nat}
    (h : boundaryEdge cycle u v = true) : u ∈ cycle ∧ v ∈ cycle := by
  obtain ⟨i, hi, hends⟩ := (boundaryEdge_true_iff cycle u v).mp h
  have hn : (i + 1) % cycle.length < cycle.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hi)
  rcases hends with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · exact ⟨hu ▸ polygon_getD_mem cycle i hi, hv ▸ polygon_getD_mem cycle _ hn⟩
  · exact ⟨hu ▸ polygon_getD_mem cycle _ hn, hv ▸ polygon_getD_mem cycle i hi⟩

structure CommonEdge where
  first : Fin S.incidence.faces.length
  second : Fin S.incidence.faces.length
  distinct : first ≠ second
  start : Nat
  finish : Nat
  first_boundary : boundaryEdge (S.incidence.faces.getD first.val []) start finish = true
  second_boundary : boundaryEdge (S.incidence.faces.getD second.val []) start finish = true

namespace CommonEdge

variable {S} (e : S.CommonEdge)

def firstStart : S.Corner :=
  ⟨e.first, e.start, (boundaryEdge_endpoints_mem e.first_boundary).1⟩

def firstFinish : S.Corner :=
  ⟨e.first, e.finish, (boundaryEdge_endpoints_mem e.first_boundary).2⟩

def secondStart : S.Corner :=
  ⟨e.second, e.start, (boundaryEdge_endpoints_mem e.second_boundary).1⟩

def secondFinish : S.Corner :=
  ⟨e.second, e.finish, (boundaryEdge_endpoints_mem e.second_boundary).2⟩

def firstPoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : S.FacePoint :=
  ⟨e.first, AffineMap.lineMap ((S.polygon e.first).vertex e.start)
    ((S.polygon e.first).vertex e.finish) t,
    (S.polygon e.first).isClosed.frontier_subset
      ((S.polygon e.first).boundary_segment_subset_frontier e.start e.finish e.first_boundary
        (lineMap_mem_segment ℝ _ _ ht))⟩

def secondPoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : S.FacePoint :=
  ⟨e.second, AffineMap.lineMap ((S.polygon e.second).vertex e.start)
    ((S.polygon e.second).vertex e.finish) t,
    (S.polygon e.second).isClosed.frontier_subset
      ((S.polygon e.second).boundary_segment_subset_frontier e.start e.finish e.second_boundary
        (lineMap_mem_segment ℝ _ _ ht))⟩

end CommonEdge

def NoncrossingCornerPartition (rotations : VertexRotations) (partition : Setoid S.Corner) : Prop :=
  ∀ c d e f : S.Corner, e.vertex = c.vertex → c ≠ d → e ≠ f →
    partition.r c d → partition.r e f → ¬ partition.r c e →
    ¬ ChordsInterlace (rotations.getD c.vertex []) (c.chord d) (e.chord f)

structure OriginalCut where
  partition : Setoid S.Corner
  same_vertex : ∀ c d, partition.r c d → c.vertex = d.vertex
  rotations : VertexRotations
  rotations_valid : IsRotationSystem S.incidence rotations
  noncrossing : S.NoncrossingCornerPartition rotations partition
  retained : S.CommonEdge → Prop
  endpoints : ∀ e, retained e →
    partition.r e.firstStart e.secondStart ∧ partition.r e.firstFinish e.secondFinish

namespace OriginalCut

variable {S} (C : S.OriginalCut)

inductive Identifies : S.FacePoint → S.FacePoint → Prop
  | corner (c d : S.Corner) (h : C.partition.r c d) :
      Identifies c.facePoint d.facePoint
  | edge (e : S.CommonEdge) (he : C.retained e) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Identifies (e.firstPoint t ht) (e.secondPoint t ht)

abbrev Space := Quot C.Identifies

end OriginalCut

end PolyhedralSurface

structure VertexUnfolding (S : PolyhedralSurface) where
  cut : S.OriginalCut
  place : Fin S.incidence.faces.length → Plane → Plane
  rigid : ∀ f p q, euclideanSq (place f p) (place f q) = euclideanSq p q
  corner_agreement : ∀ c d : S.Corner, cut.partition.r c d →
    place c.face ((S.polygon c.face).vertex c.vertex) =
      place d.face ((S.polygon d.face).vertex d.vertex)
  connected : ConnectedSpace cut.Space
  interiors_disjoint : ∀ f g, f ≠ g →
    Disjoint (interior (place f '' (S.polygon f).region))
      (interior (place g '' (S.polygon g).region))

def HasVertexUnfolding (S : PolyhedralSurface) : Prop := Nonempty (VertexUnfolding S)

def vertexObstructionOrders : Set Nat :=
  {n | ∃ S : PolyhedralSurface, ¬ HasVertexUnfolding S ∧ S.incidence.vertices = n}

def edgeObstructionOrders : Set Nat :=
  {n | ∃ S : PolyhedralSurface, ¬ HasVertexUnfolding S ∧ S.incidence.edges.length = n}

def faceObstructionOrders : Set Nat :=
  {n | ∃ S : PolyhedralSurface, ¬ HasVertexUnfolding S ∧ S.incidence.faces.length = n}

end Ununfoldability.Vertex

namespace UnunfoldabilityVertexChallenge

open Ununfoldability.Vertex

theorem smallSurfaceVertexUnfolding (S : PolyhedralSurface)
    (h : S.incidence.vertices ≤ 9) : HasVertexUnfolding S := by
  sorry

theorem sharpMinima :
    IsLeast vertexObstructionOrders 10 ∧
      IsLeast edgeObstructionOrders 15 ∧ IsLeast faceObstructionOrders 7 := by
  sorry

theorem sharpExample :
    ∃ S : PolyhedralSurface,
      S.incidence.vertices = 10 ∧ S.incidence.edges.length = 15 ∧
      S.incidence.faces.length = 7 ∧ ¬ HasVertexUnfolding S := by
  sorry

theorem cubicEqualityCase (S : PolyhedralSurface) (h : ¬ HasVertexUnfolding S)
    (hsize : S.incidence.faces.length = 7 ∨ S.incidence.edges.length = 15) :
    S.incidence.vertices = 10 ∧ S.incidence.edges.length = 15 ∧ S.incidence.faces.length = 7 ∧
      ∀ v : Fin S.incidence.vertices, Minima.degree S.incidence v = 3 := by
  sorry

end UnunfoldabilityVertexChallenge

end
