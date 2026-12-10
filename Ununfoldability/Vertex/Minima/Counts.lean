module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.SplitIfs

@[expose] public section

/-!
# The counting part of the vertex-unfolding minimum

These are consequences of the usual Euler and incidence identities.  They
do not assume that the nine-vertex geometric theorem has been formalized.
In particular, the hypotheses `10 ≤ c.vertices` in the sharp-count lemmas
are visible hypotheses, not fields in a purported polyhedron definition.
-/

namespace Ununfoldability.Vertex.Minima

open scoped BigOperators

/-- Numerical incidence data of a polyhedral sphere.  This structure records
only counts and incidence identities; it is not a definition of an embedded
polyhedron, a spherical map, or an unfolding. -/
structure IncidenceCounts where
  vertices : ℕ
  edges : ℕ
  faces : ℕ
  vertexDegree : Fin vertices → ℕ
  faceDegree : Fin faces → ℕ
  vertexDegree_ge : ∀ v, 3 ≤ vertexDegree v
  faceDegree_ge : ∀ f, 3 ≤ faceDegree f
  vertex_sum : ∑ v, vertexDegree v = 2 * edges
  face_sum : ∑ f, faceDegree f = 2 * edges
  euler : vertices + faces = edges + 2

namespace IncidenceCounts

/-- Number of faces with more than three boundary edges. -/
def exceptionalFaces (c : IncidenceCounts) : ℕ :=
  (Finset.univ.filter fun f => 3 < c.faceDegree f).card

/-- Total surplus of face degrees over three. -/
def faceExcess (c : IncidenceCounts) : ℕ :=
  ∑ f, (c.faceDegree f - 3)

theorem three_vertices_le_twice_edges (c : IncidenceCounts) :
    3 * c.vertices ≤ 2 * c.edges := by
  calc
    3 * c.vertices = ∑ _v : Fin c.vertices, 3 := by simp [Nat.mul_comm]
    _ ≤ ∑ v, c.vertexDegree v := Finset.sum_le_sum fun v _ => c.vertexDegree_ge v
    _ = 2 * c.edges := c.vertex_sum

theorem faceExcess_add_three_faces (c : IncidenceCounts) :
    c.faceExcess + 3 * c.faces = 2 * c.edges := by
  calc
    c.faceExcess + 3 * c.faces =
        (∑ f, (c.faceDegree f - 3)) + ∑ _f : Fin c.faces, 3 := by
      simp [faceExcess, Nat.mul_comm]
    _ = ∑ f, (c.faceDegree f - 3 + 3) := (Finset.sum_add_distrib).symm
    _ = ∑ f, c.faceDegree f := by
      apply Finset.sum_congr rfl
      intro f _
      exact Nat.sub_add_cancel (c.faceDegree_ge f)
    _ = 2 * c.edges := c.face_sum

theorem exceptionalFaces_le_faceExcess (c : IncidenceCounts) :
    c.exceptionalFaces ≤ c.faceExcess := by
  classical
  unfold exceptionalFaces faceExcess
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro f _
  split_ifs with h
  · omega
  · exact Nat.zero_le _

theorem exceptionalFaces_add_three_faces (c : IncidenceCounts) :
    c.exceptionalFaces + 3 * c.faces ≤ 2 * c.edges := by
  have he := c.exceptionalFaces_le_faceExcess
  have hs := c.faceExcess_add_three_faces
  omega

/-- Euler's formula eliminates the edge count from the degree bound. -/
theorem vertices_le_twice_faces_sub_four (c : IncidenceCounts) :
    c.vertices + 4 ≤ 2 * c.faces := by
  have hd := c.three_vertices_le_twice_edges
  have he := c.euler
  omega

/-- The nine possible count triples before the finite incidence census.
No graph-enumeration or geometric exhaustiveness is asserted here. -/
def CandidateRange (v e f : ℕ) : Prop :=
  (v = 7 ∧ e = 12 ∧ f = 7) ∨
  (v = 8 ∧ e = 13 ∧ f = 7) ∨
  (v = 8 ∧ e = 14 ∧ f = 8) ∨
  (v = 8 ∧ e = 15 ∧ f = 9) ∨
  (v = 9 ∧ e = 14 ∧ f = 7) ∨
  (v = 9 ∧ e = 15 ∧ f = 8) ∨
  (v = 9 ∧ e = 16 ∧ f = 9) ∨
  (v = 9 ∧ e = 17 ∧ f = 10) ∨
  (v = 9 ∧ e = 18 ∧ f = 11)

/-- The counting reduction used in the nine-vertex proof: once the small-face
and at-most-two-exceptional-face classes have been handled, precisely these
nine ranges remain. -/
theorem candidateRange_of_small_order (c : IncidenceCounts)
    (hv : c.vertices ≤ 9) (hf : 7 ≤ c.faces)
    (hx : 3 ≤ c.exceptionalFaces) :
    CandidateRange c.vertices c.edges c.faces := by
  have he := c.euler
  have hs := c.exceptionalFaces_add_three_faces
  have hs' : 3 + 3 * c.faces ≤ 2 * c.edges :=
    le_trans (Nat.add_le_add_right hx _) hs
  clear hx hs
  have horders : c.vertices = 7 ∨ c.vertices = 8 ∨ c.vertices = 9 := by omega
  rcases horders with h7 | h8 | h9
  · exact Or.inl ⟨h7, by omega, by omega⟩
  · have hedges : c.edges = 13 ∨ c.edges = 14 ∨ c.edges = 15 := by omega
    rcases hedges with h13 | h14 | h15
    · exact Or.inr (Or.inl ⟨h8, h13, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h8, h14, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h8, h15, by omega⟩)))
  · have hedges : c.edges = 14 ∨ c.edges = 15 ∨ c.edges = 16 ∨
        c.edges = 17 ∨ c.edges = 18 := by omega
    apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr
    rcases hedges with h14 | h15 | h16 | h17 | h18
    · exact Or.inl ⟨h9, h14, by omega⟩
    · exact Or.inr (Or.inl ⟨h9, h15, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h9, h16, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h9, h17, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h9, h18, by omega⟩)))

/-- Equality in the minimum-degree sum forces every vertex to be cubic. -/
theorem cubic_of_degree_sum_eq (c : IncidenceCounts)
    (he : 2 * c.edges = 3 * c.vertices) :
    ∀ v, c.vertexDegree v = 3 := by
  have hsum : (∑ v, (c.vertexDegree v - 3)) = 0 := by
    have hdecomp : (∑ v, (c.vertexDegree v - 3)) + 3 * c.vertices =
        2 * c.edges := by
      calc
        (∑ v, (c.vertexDegree v - 3)) + 3 * c.vertices =
            (∑ v, (c.vertexDegree v - 3)) + ∑ _v : Fin c.vertices, 3 := by
          simp [Nat.mul_comm]
        _ = ∑ v, (c.vertexDegree v - 3 + 3) := (Finset.sum_add_distrib).symm
        _ = ∑ v, c.vertexDegree v := by
          apply Finset.sum_congr rfl
          intro v _
          exact Nat.sub_add_cancel (c.vertexDegree_ge v)
        _ = 2 * c.edges := c.vertex_sum
    omega
  intro v
  have hle : c.vertexDegree v - 3 ≤ ∑ w, (c.vertexDegree w - 3) :=
    Finset.single_le_sum (f := fun w : Fin c.vertices => c.vertexDegree w - 3)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have hv := c.vertexDegree_ge v
  omega

/-- The edge lower bound follows once the geometric vertex lower bound has
been supplied. -/
theorem fifteen_le_edges (c : IncidenceCounts) (hv : 10 ≤ c.vertices) :
    15 ≤ c.edges := by
  have hd := c.three_vertices_le_twice_edges
  omega

/-- With the vertex lower bound, a seven-face obstruction is forced to have
the count triple `(10,15,7)` and all vertices cubic. -/
theorem counts_of_seven_faces (c : IncidenceCounts)
    (hv : 10 ≤ c.vertices) (hf : c.faces = 7) :
    c.vertices = 10 ∧ c.edges = 15 ∧ (∀ v, c.vertexDegree v = 3) := by
  have hd := c.three_vertices_le_twice_edges
  have he := c.euler
  have hv' : c.vertices = 10 := by omega
  have he' : c.edges = 15 := by omega
  exact ⟨hv', he', c.cubic_of_degree_sum_eq (by omega)⟩

/-- The analogous consequence of a fifteen-edge obstruction. -/
theorem counts_of_fifteen_edges (c : IncidenceCounts)
    (hv : 10 ≤ c.vertices) (he : c.edges = 15) :
    c.vertices = 10 ∧ c.faces = 7 ∧ (∀ v, c.vertexDegree v = 3) := by
  have hd := c.three_vertices_le_twice_edges
  have heuler := c.euler
  have hv' : c.vertices = 10 := by omega
  have hf' : c.faces = 7 := by omega
  exact ⟨hv', hf', c.cubic_of_degree_sum_eq (by omega)⟩

end IncidenceCounts
end Ununfoldability.Vertex.Minima
