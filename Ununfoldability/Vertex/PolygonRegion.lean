module

public import Ununfoldability.Vertex.PolygonBoundary
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Connected.Basic

@[expose] public section

noncomputable section

/-!
# Intact polygon regions with their actual simple boundaries

The data describe the ordinary filled planar polygon: its interior is
connected and nonempty, its region is the closure of that interior, and
its frontier is exactly the original simple polygonal boundary. The hull
containment and all boundary conditions are ordinary geometric properties;
there is no support-model, corner-exclusion, or unfolding premise.

Flat original vertices are allowed. The region is not required to be convex.
This is an uncompiled source draft.
-/

namespace Ununfoldability.Vertex

open Set

structure PolygonRegion (cycle : List Nat) where
  region : Set Plane
  vertex : Nat → Plane
  simple_boundary : SimplePolygonBoundary cycle vertex
  interior_connected : IsConnected (interior region)
  closure_interior : closure (interior region) = region
  frontier_eq : frontier region = polygonBoundary cycle vertex
  hull_containment : region ⊆ convexHull ℝ (vertex '' (cycle.toFinset : Set Nat))

theorem polygonEdge_affine_image (e : Plane ≃ᵃ[ℝ] Plane)
    (cycle : List Nat) (point : Nat → Plane) (i : Nat) :
    e '' polygonEdge cycle point i =
      polygonEdge cycle (fun v => e (point v)) i := by
  exact image_segment ℝ e.toAffineMap _ _

theorem polygonBoundary_affine_image (e : Plane ≃ᵃ[ℝ] Plane)
    (cycle : List Nat) (point : Nat → Plane) :
    e '' polygonBoundary cycle point = polygonBoundary cycle (fun v => e (point v)) := by
  ext p
  constructor
  · rintro ⟨q, ⟨i, hi, hq⟩, rfl⟩
    refine ⟨i, hi, ?_⟩
    rw [← polygonEdge_affine_image]
    exact Set.mem_image_of_mem e hq
  · rintro ⟨i, hi, hp⟩
    rw [← polygonEdge_affine_image] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact ⟨q, ⟨i, hi, hq⟩, rfl⟩

namespace PolygonRegion

variable {cycle : List Nat} (P : PolygonRegion cycle)

include P in
theorem cycle_nodup : cycle.Nodup := P.simple_boundary.cycle_nodup

include P in
theorem cycle_length_ge_three : 3 ≤ cycle.length := P.simple_boundary.length_ge_three

theorem vertex_inj : Set.InjOn P.vertex (cycle.toFinset : Set Nat) :=
  P.simple_boundary.vertex_inj

theorem interior_nonempty : (interior P.region).Nonempty := P.interior_connected.nonempty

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

theorem interior_avoids_edge (i : Nat) (hi : i < cycle.length) :
    Disjoint (interior P.region) (polygonEdge cycle P.vertex i) :=
  disjoint_interior_frontier.mono_right (P.edge_subset_frontier i hi)

theorem vertex_not_mem_boundary_segment (v u w : Nat)
    (hv : v ∈ cycle) (hedge : Minima.boundaryEdge cycle u w = true)
    (hvu : v ≠ u) (hvw : v ≠ w) :
    P.vertex v ∉ segment ℝ (P.vertex u) (P.vertex w) :=
  P.simple_boundary.vertex_not_mem_boundary_segment v u w hv hedge hvu hvw

/-- Reverse the boundary traversal without changing any original vertex
or any point of the filled face. -/
def reverse : PolygonRegion cycle.reverse where
  region := P.region
  vertex := P.vertex
  simple_boundary := P.simple_boundary.reverse
  interior_connected := P.interior_connected
  closure_interior := P.closure_interior
  frontier_eq := P.frontier_eq.trans (polygonBoundary_reverse cycle P.vertex).symm
  hull_containment := by simpa only [List.toFinset_reverse] using P.hull_containment

/-- An invertible affine change of coordinates transports the entire
intact polygon and its actual boundary, preserving every primitive region
condition. It is used for proofs, without changing the original surface. -/
def affineImage (e : Plane ≃ᵃ[ℝ] Plane) : PolygonRegion cycle := by
  let home : Plane ≃ₜ Plane := e.toContinuousAffineEquiv.toHomeomorph
  refine {
    region := e '' P.region
    vertex := fun v => e (P.vertex v)
    simple_boundary := ?_
    interior_connected := ?_
    closure_interior := ?_
    frontier_eq := ?_
    hull_containment := ?_ }
  · refine ⟨P.cycle_length_ge_three, P.cycle_nodup, ?_, ?_⟩
    · intro u hu v hv heq
      exact P.vertex_inj hu hv (e.injective heq)
    · intro i hi j hj hij p hpi hpj
      rw [← polygonEdge_affine_image] at hpi hpj
      obtain ⟨q, hqi, hqp⟩ := hpi
      obtain ⟨r, hrj, hrp⟩ := hpj
      have hqr : q = r := e.injective (hqp.trans hrp.symm)
      subst r
      rcases P.simple_boundary.edge_meet i hi j hj hij q hqi hrj with hq | hq
      · exact Or.inl (hqp.symm.trans (congrArg e hq))
      · exact Or.inr (hqp.symm.trans (congrArg e hq))
  · change IsConnected (interior (home '' P.region))
    rw [← home.image_interior]
    exact P.interior_connected.image home home.continuous.continuousOn
  · change closure (interior (home '' P.region)) = home '' P.region
    rw [← home.image_interior, ← home.image_closure, P.closure_interior]
  · change frontier (home '' P.region) = _
    rw [← home.image_frontier, P.frontier_eq]
    exact polygonBoundary_affine_image e cycle P.vertex
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := hp
    have hmem := Set.mem_image_of_mem e (P.hull_containment hq)
    change e q ∈ e.toAffineMap '' convexHull ℝ (P.vertex '' (cycle.toFinset : Set Nat)) at hmem
    rw [e.toAffineMap.image_convexHull, Set.image_image] at hmem
    exact hmem

@[simp] theorem affineImage_region (e : Plane ≃ᵃ[ℝ] Plane) :
    (P.affineImage e).region = e '' P.region := rfl

@[simp] theorem affineImage_vertex (e : Plane ≃ᵃ[ℝ] Plane) (v : Nat) :
    (P.affineImage e).vertex v = e (P.vertex v) := rfl

end PolygonRegion

end Ununfoldability.Vertex

end
