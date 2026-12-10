module

public import Ununfoldability.Vertex.Minima.Boundary
public import Ununfoldability.Vertex.Minima.Counts

@[expose] public section

/-!
# Exact incidence validation for the candidate catalogue

`Incidence.WellFormed` spells out the finite properties checked here:
bounded vertex labels, simple face cycles, distinct nonloop edges, exact
two-face boundary incidence, minimum vertex degree, Euler's identity, the
two incidence sums, and the common-cell rule for pairs of face cycles.

These properties do not assert planarity, 3-connectivity, the existence of
an embedded spatial realization, or exhaustion of all polyhedral maps.
In particular, this checker is not a replacement for the separate census
coverage argument.
-/

namespace Ununfoldability.Vertex.Minima.Incidence

def allBoundaryEdges (g : Incidence) : List Pair :=
  g.faces.flatMap boundaryEdges

def commonVertices (first second : List Nat) : List Nat :=
  first.filter second.contains

/-- Face cycles share at most two vertices. If they share two, those
vertices form a boundary edge of both faces, not merely a common pair. -/
def FacePairValid (first second : List Nat) : Prop :=
  let common := commonVertices first second
  common.length ≤ 2 ∧
    (common.length = 2 →
      let edge := orderedPair (common.getD 0 0) (common.getD 1 0)
      edge ∈ boundaryEdges first ∧ edge ∈ boundaryEdges second)

instance (first second : List Nat) : Decidable (FacePairValid first second) := by
  unfold FacePairValid
  infer_instance

/-- The finite incidence properties of a catalogue record. The degree-sum
identities are checked explicitly as well as the more detailed incidence
conditions, so they can be used directly by the numerical reduction. -/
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

instance (g : Incidence) : Decidable (WellFormed g) := by
  unfold WellFormed
  infer_instance

def check (g : Incidence) : Bool := decide (WellFormed g)

theorem check_sound (g : Incidence) (h : check g = true) : WellFormed g :=
  of_decide_eq_true h

theorem check_complete (g : Incidence) (h : WellFormed g) : check g = true :=
  decide_eq_true h

theorem WellFormed.face_cycle {g : Incidence} (h : WellFormed g)
    {cycle : List Nat} (hcycle : cycle ∈ g.faces) :
    3 ≤ cycle.length ∧ cycle.Nodup ∧ ∀ v ∈ cycle, v < g.vertices :=
  h.1 cycle hcycle

theorem WellFormed.edge_endpoints {g : Incidence} (h : WellFormed g)
    {edge : Pair} (hedge : edge ∈ g.edges) :
    edge.1 < edge.2 ∧ edge.2 < g.vertices :=
  h.2.2.1 edge hedge

theorem WellFormed.boundary_multiplicity {g : Incidence} (h : WellFormed g)
    {edge : Pair} (hedge : edge ∈ g.edges) :
    (allBoundaryEdges g).count edge = 2 :=
  h.2.2.2.2.1 edge hedge

theorem WellFormed.minimum_degree {g : Incidence} (h : WellFormed g)
    (v : Fin g.vertices) : 3 ≤ degree g v :=
  h.2.2.2.2.2.1 v

theorem WellFormed.euler {g : Incidence} (h : WellFormed g) :
    g.vertices + g.faces.length = g.edges.length + 2 :=
  h.2.2.2.2.2.2.1

theorem WellFormed.vertex_degree_sum {g : Incidence} (h : WellFormed g) :
    ((List.range g.vertices).map (degree g)).sum = 2 * g.edges.length :=
  h.2.2.2.2.2.2.2.1

theorem WellFormed.face_degree_sum {g : Incidence} (h : WellFormed g) :
    (g.faces.map List.length).sum = 2 * g.edges.length :=
  h.2.2.2.2.2.2.2.2.1

theorem WellFormed.face_pair {g : Incidence} (h : WellFormed g)
    (f k : Fin g.faces.length) (hfk : f.val < k.val) :
    FacePairValid (g.faces.getD f []) (g.faces.getD k []) :=
  h.2.2.2.2.2.2.2.2.2 f k hfk

open scoped BigOperators

/-- Convert verified finite incidence data to the numerical structure used
by the counting reduction. Every identity comes from the explicit checked
propositions above; no geometric minimum is inserted as a field. -/
def counts (g : Incidence) (h : WellFormed g) : IncidenceCounts where
  vertices := g.vertices
  edges := g.edges.length
  faces := g.faces.length
  vertexDegree := fun v => degree g v
  faceDegree := fun f => (g.faces.getD f []).length
  vertexDegree_ge := h.minimum_degree
  faceDegree_ge := by
    intro f
    simpa [List.getD_eq_getElem?_getD, f.isLt] using
      (h.face_cycle (List.getElem_mem f.isLt)).1
  vertex_sum := by
    calc
      (∑ v : Fin g.vertices, degree g v) =
          ∑ v ∈ Finset.range g.vertices, degree g v :=
        Fin.sum_univ_eq_sum_range _ _
      _ = ((List.range g.vertices).map (degree g)).sum := by
        have hrange : (List.range g.vertices).toFinset = Finset.range g.vertices := by
          ext v
          simp
        simpa only [hrange] using
          List.sum_toFinset (degree g) (List.nodup_range (n := g.vertices))
      _ = 2 * g.edges.length := h.vertex_degree_sum
  face_sum := by
    calc
      (∑ f : Fin g.faces.length, (g.faces.getD f []).length) =
          ∑ f : Fin g.faces.length, (g.faces[f.val]).length := by
        apply Finset.sum_congr rfl
        intro f _
        simp [List.getD_eq_getElem?_getD, f.isLt]
      _ = (g.faces.map List.length).sum := Fin.sum_univ_fun_getElem g.faces List.length
      _ = 2 * g.edges.length := h.face_degree_sum
  euler := h.euler

end Ununfoldability.Vertex.Minima.Incidence
