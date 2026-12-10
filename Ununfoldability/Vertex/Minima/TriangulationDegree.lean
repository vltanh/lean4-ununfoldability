module

public import Ununfoldability.Vertex.Minima.FanLinks
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Finset.Max

@[expose] public section

noncomputable section

/-! Exact incidence double counts for a closed triangular complex.
The average-degree bound used in normalized-star enumeration is proved
from triangle sizes and the two-triangle edge condition. Uncompiled draft. -/

namespace Ununfoldability.Vertex.Minima.TriangulationSearch

open scoped BigOperators

def vertexStar (T : Complex) (v : Nat) : Complex := T.filter fun t => v ∈ t

theorem neighbors_card_lt {n : Nat} {T : Complex} {v : Nat} (hv : v < n) :
    (neighbors n T v).card < n := by
  have hsub : neighbors n T v ⊆ (Finset.range n).erase v := by
    intro a ha
    obtain ⟨hab, hne, _⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_erase.mpr ⟨hne, hab⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hv), Finset.card_range] at hc
  omega

theorem edgeCount_two_of_neighbor {n : Nat} {T : Complex}
    (hclosed : ∀ e ∈ allEdges n, edgeCount T e = 0 ∨ edgeCount T e = 2)
    {v a : Nat} (hv : v < n) (ha : a ∈ neighbors n T v) :
    edgeCount T (v, a) = 2 := by
  obtain ⟨hab, hne, t, ht, hvt, hat⟩ := Finset.mem_filter.mp ha
  have hab' := Finset.mem_range.mp hab
  have he : orderedPair v a ∈ allEdges n := by
    apply mem_allEdges.mpr
    dsimp [orderedPair]
    omega
  have hp : 0 < edgeCount T (v, a) :=
    Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hvt, hat⟩⟩
  rcases hclosed (orderedPair v a) he with hz | htwo
  · rw [edgeCount_ordered] at hz
    omega
  · rwa [edgeCount_ordered] at htwo

/-- Each incident triangle contributes two edge incidences at the vertex,
and each neighboring edge contributes exactly two incident triangles. -/
theorem neighbors_card_eq_star_card {n : Nat} {T : Complex}
    (hvalid : T ⊆ triangles n)
    (hclosed : ∀ e ∈ allEdges n, edgeCount T e = 0 ∨ edgeCount T e = 2)
    (v : Nat) (hv : v < n) :
    (neighbors n T v).card = (vertexStar T v).card := by
  have habove (a : Nat) (ha : a ∈ neighbors n T v) :
      ((vertexStar T v).bipartiteAbove (fun a t => a ∈ t) a).card = 2 := by
    change ((T.filter fun t => v ∈ t).filter fun t => a ∈ t).card = 2
    rw [Finset.filter_filter]
    exact edgeCount_two_of_neighbor hclosed hv ha
  have hbelow (t : Triangle) (ht : t ∈ vertexStar T v) :
      ((neighbors n T v).bipartiteBelow (fun a t => a ∈ t) t).card = 2 := by
    obtain ⟨htT, hvt⟩ := Finset.mem_filter.mp ht
    have htriangle := Finset.mem_powersetCard.mp (hvalid htT)
    have heq : (neighbors n T v).bipartiteBelow (fun a t => a ∈ t) t = t.erase v := by
      ext a
      constructor
      · intro ha
        obtain ⟨haN, hat⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp haN).2.1, hat⟩
      · intro ha
        obtain ⟨hav, hat⟩ := Finset.mem_erase.mp ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨htriangle.1 hat, hav, t, htT, hvt, hat⟩, hat⟩
    rw [heq, Finset.card_erase_of_mem hvt, htriangle.2]
  have hdouble := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun (a : Nat) (t : Triangle) => a ∈ t)
    (s := neighbors n T v) (t := vertexStar T v)
  have hleft :
      (∑ a ∈ neighbors n T v,
        ((vertexStar T v).bipartiteAbove (fun a t => a ∈ t) a).card) =
        2 * (neighbors n T v).card := by
    calc
      _ = ∑ _a ∈ neighbors n T v, 2 := Finset.sum_congr rfl habove
      _ = _ := by simp [Nat.mul_comm]
  have hright :
      (∑ t ∈ vertexStar T v,
        ((neighbors n T v).bipartiteBelow (fun a t => a ∈ t) t).card) =
        2 * (vertexStar T v).card := by
    calc
      _ = ∑ _t ∈ vertexStar T v, 2 := Finset.sum_congr rfl hbelow
      _ = _ := by simp [Nat.mul_comm]
  omega

theorem sum_star_card {n : Nat} {T : Complex} (hvalid : T ⊆ triangles n) :
    (∑ v ∈ Finset.range n, (vertexStar T v).card) = 3 * T.card := by
  have hdouble := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun (v : Nat) (t : Triangle) => v ∈ t) (s := Finset.range n) (t := T)
  change (∑ v ∈ Finset.range n, (vertexStar T v).card) =
    ∑ t ∈ T, ((Finset.range n).filter fun v => v ∈ t).card at hdouble
  rw [hdouble]
  calc
    _ = ∑ _t ∈ T, 3 := by
      apply Finset.sum_congr rfl
      intro t ht
      have htriangle := Finset.mem_powersetCard.mp (hvalid ht)
      have heq : ((Finset.range n).filter fun v => v ∈ t) = t := by
        ext v
        exact ⟨fun h => (Finset.mem_filter.mp h).2,
          fun h => Finset.mem_filter.mpr ⟨htriangle.1 h, h⟩⟩
      rw [heq, htriangle.2]
    _ = _ := by simp [Nat.mul_comm]

theorem sum_neighbors_card {n : Nat} {T : Complex}
    (hvalid : T ⊆ triangles n)
    (hclosed : ∀ e ∈ allEdges n, edgeCount T e = 0 ∨ edgeCount T e = 2) :
    (∑ v ∈ Finset.range n, (neighbors n T v).card) = 3 * T.card := by
  calc
    _ = ∑ v ∈ Finset.range n, (vertexStar T v).card := by
      apply Finset.sum_congr rfl
      intro v hv
      exact neighbors_card_eq_star_card hvalid hclosed v (Finset.mem_range.mp hv)
    _ = _ := sum_star_card hvalid

theorem maximal_degree_vertex {n : Nat} {T : Complex} (hn : 4 ≤ n)
    (hvalid : T ⊆ triangles n)
    (hclosed : ∀ e ∈ allEdges n, edgeCount T e = 0 ∨ edgeCount T e = 2)
    (hsize : T.card = 2 * n - 4) :
    ∃ v < n,
      (∀ w < n, (neighbors n T w).card ≤ (neighbors n T v).card) ∧
      6 * n - 12 ≤ n * (neighbors n T v).card := by
  obtain ⟨v, hv, hmax⟩ := (Finset.range n).exists_max_image
    (fun v => (neighbors n T v).card) ⟨0, Finset.mem_range.mpr (by omega)⟩
  refine ⟨v, Finset.mem_range.mp hv, fun w hw => hmax w (Finset.mem_range.mpr hw), ?_⟩
  have hsum := sum_neighbors_card hvalid hclosed
  have hbound : (∑ w ∈ Finset.range n, (neighbors n T w).card) ≤
      n * (neighbors n T v).card := by
    calc
      _ ≤ ∑ _w ∈ Finset.range n, (neighbors n T v).card := Finset.sum_le_sum hmax
      _ = _ := by simp [Nat.mul_comm]
  omega

end Ununfoldability.Vertex.Minima.TriangulationSearch

end

