module

public import Ununfoldability.Vertex.PolygonRegion
public import Ununfoldability.Vertex.TrailPlacement
public import Ununfoldability.Vertex.Noncrossing
public import Ununfoldability.Vertex.Minima.Incidence
public import Ununfoldability.Vertex.Minima.HullExclusion
public import Mathlib.Topology.Homeomorph.Defs

@[expose] public section

noncomputable section

/-!
# Embedded polyhedral spheres with intact original polygonal faces

This model records spatial coordinates, actual regular closed simple polygon
regions, affine isometric face charts, exact common cells, a spherical
underlying space, and 3-connectivity of the original graph.  Concave faces
and marked flat corners are permitted.  The finite incidence identities
are explicit regular-cell data, not conclusions about unfoldability.

No support-model choice, certificate coverage, residual resolution, or
unfolding theorem is a field.  The model therefore does not absorb any of
the remaining minimum-theorem proof obligations.  Uncompiled draft.
-/

namespace Ununfoldability.Vertex

open Set
open Minima
open scoped BigOperators

def spatialEuclideanSq (p q : Space) : ℝ := ∑ i, (q i - p i) ^ 2

/-- The ordinary Euclidean unit sphere, in the coordinate representation
whose ambient product topology is the usual topology of three-space. -/
def standardSphere : Set Space := {p | ∑ i, p i ^ 2 = 1}

def adjacentAway (g : Incidence) (removed : Finset Nat) (u v : Nat) : Prop :=
  u < g.vertices ∧ v < g.vertices ∧ u ∉ removed ∧ v ∉ removed ∧
    orderedPair u v ∈ g.edges

/-- Deleting any zero, one, or two vertices leaves the original graph
connected.  This is an ordinary incidence property, independent of geometry
and of all support certificates. -/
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

def geometry : FaceGeometry S.incidence where
  region f := (S.polygon f).region
  vertex f := (S.polygon f).vertex
  vertex_mem f v hv := (S.polygon f).vertex_mem v hv
  interior_nonempty f := (S.polygon f).interior_nonempty

def faceRegion (f : Fin S.incidence.faces.length) : Set Space :=
  S.chart f '' (S.polygon f).region

def carrier : Set Space := ⋃ f, S.faceRegion f

def counts : Minima.IncidenceCounts :=
  S.incidence.counts S.incidence_wellFormed

theorem face_labels_bounded (f : Fin S.incidence.faces.length) :
    ∀ v ∈ S.incidence.faces.getD f.val [], v < S.incidence.vertices := by
  have hf := S.incidence_wellFormed.face_cycle (List.getElem_mem f.isLt)
  simpa [List.getD_eq_getElem?_getD, f.isLt] using hf.2.2

theorem face_vertex_injective (f : Fin S.incidence.faces.length) :
    Set.InjOn (S.geometry.vertex f)
      ((S.incidence.faces.getD f.val []).toFinset : Set Nat) :=
  (S.polygon f).vertex_inj

theorem face_hull_containment (f : Fin S.incidence.faces.length) :
    S.geometry.region f ⊆ convexHull ℝ
      (S.geometry.vertex f '' ((S.incidence.faces.getD f.val []).toFinset : Set Nat)) :=
  (S.polygon f).hull_containment

theorem chart_injective (f : Fin S.incidence.faces.length) :
    Function.Injective (S.chart f) := by
  intro p q hpq
  have hd := S.chart_isometric f p q
  rw [hpq] at hd
  have hz : euclideanSq p q = 0 := by
    simpa [spatialEuclideanSq] using hd.symm
  have hx : p.1 = q.1 := by
    dsimp [euclideanSq] at hz
    nlinarith [sq_nonneg (q.1 - p.1), sq_nonneg (q.2 - p.2)]
  have hy : p.2 = q.2 := by
    dsimp [euclideanSq] at hz
    nlinarith [sq_nonneg (q.1 - p.1), sq_nonneg (q.2 - p.2)]
  exact Prod.ext hx hy

theorem vertex_mem_faceRegion (f : Fin S.incidence.faces.length) (v : Nat)
    (hv : v ∈ S.incidence.faces.getD f.val []) : S.point v ∈ S.faceRegion f :=
  ⟨(S.polygon f).vertex v, (S.polygon f).vertex_mem v hv, S.chart_vertex f v hv⟩

theorem face_intersection (f h : Fin S.incidence.faces.length) (hne : f ≠ h) :
    S.faceRegion f ∩ S.faceRegion h = commonSpatialCell S.incidence S.point f h :=
  S.pair_intersection f h hne

theorem spherical_carrier : Nonempty (↥S.carrier ≃ₜ ↥standardSphere) := S.sphere

end PolyhedralSurface

end Ununfoldability.Vertex

end
