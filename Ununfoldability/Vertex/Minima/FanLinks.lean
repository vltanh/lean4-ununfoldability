module

public import Ununfoldability.Vertex.Minima.FanConnectivity

@[expose] public section

noncomputable section

/-!
# Cyclic vertex links of the fan subdivision

An edge belongs to two distinct triangles, so its two opposite vertices
are exactly the two neighbors in the vertex link. Connectivity is proved
by propagation through the actual original rotation system. A finite
growth argument shows that the explicit `linkReach` checker reaches its
entire component within the number of original vertices.

The resulting `CyclicLinks` theorem derives every field of the normalized
census's link test from ordinary incidence and rotation hypotheses.
Uncompiled source draft.
-/

namespace Ununfoldability.Vertex.Minima.TriangulationSearch

open scoped BigOperators

theorem edgeCount_ordered (P : Complex) (u v : Nat) :
    edgeCount P (orderedPair u v) = edgeCount P (u, v) := by
  rcases le_total u v with huv | hvu
  · simp only [orderedPair, min_eq_left huv, max_eq_right huv]
  · have hswap : edgeFaces P (v, u) = edgeFaces P (u, v) := by
      ext t
      simp only [edgeFaces, Finset.mem_filter]
      tauto
    simp only [orderedPair, min_eq_right hvu, max_eq_left hvu, edgeCount, hswap]

private theorem triangle_eq_of_three {t : Triangle} (hcard : t.card = 3)
    {u v w : Nat} (hu : u ∈ t) (hv : v ∈ t) (hw : w ∈ t)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) : t = {u, v, w} := by
  have hsub : ({u, v, w} : Triangle) ⊆ t := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hc : ({u, v, w} : Triangle).card = 3 := by simp [huv, huw, hvw]
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

private def oppositeVertices (v a : Nat) (t : Triangle) : Finset Nat := (t.erase v).erase a

/-- Closed triangle-edge incidence gives degree two in every vertex link. -/
theorem link_degree_two {n : Nat} {P : Complex}
    (hvalid : P ⊆ triangles n)
    (hclosed : ∀ e ∈ allEdges n, edgeCount P e = 0 ∨ edgeCount P e = 2)
    (v : Nat) (hv : v < n) (a : Nat) (ha : a ∈ neighbors n P v) :
    ((neighbors n P v).filter fun b => linkAdjacent P v a b).card = 2 := by
  obtain ⟨habound, hav, t₀, ht₀, hvt₀, hat₀⟩ := Finset.mem_filter.mp ha
  have habound' : a < n := Finset.mem_range.mp habound
  have he : orderedPair v a ∈ allEdges n := by
    apply mem_allEdges.mpr
    dsimp [orderedPair]
    omega
  have hpositive : 0 < edgeCount P (v, a) :=
    Finset.card_pos.mpr ⟨t₀, Finset.mem_filter.mpr ⟨ht₀, hvt₀, hat₀⟩⟩
  have htwo : edgeCount P (v, a) = 2 := by
    rcases hclosed (orderedPair v a) he with hzero | htwo
    · rw [edgeCount_ordered] at hzero
      omega
    · rwa [edgeCount_ordered] at htwo
  have hcard (t : Triangle) (ht : t ∈ P) : t.card = 3 :=
    (Finset.mem_powersetCard.mp (hvalid ht)).2
  have hbounded (t : Triangle) (ht : t ∈ P) {b : Nat} (hb : b ∈ t) : b < n :=
    Finset.mem_range.mp ((Finset.mem_powersetCard.mp (hvalid ht)).1 hb)
  have hopposite (t : Triangle) (ht : t ∈ edgeFaces P (v, a)) :
      (oppositeVertices v a t).card = 1 := by
    obtain ⟨htP, hvt, hat⟩ := Finset.mem_filter.mp ht
    have haerase : a ∈ t.erase v := Finset.mem_erase.mpr ⟨hav, hat⟩
    rw [oppositeVertices, Finset.card_erase_of_mem haerase,
      Finset.card_erase_of_mem hvt, hcard t htP]
  have hdisjoint : ((edgeFaces P (v, a) : Complex) : Set Triangle).PairwiseDisjoint
      (oppositeVertices v a) := by
    intro s hs t ht hst
    apply Finset.disjoint_left.mpr
    intro b hbs hbt
    obtain ⟨hsP, hvs, has⟩ := Finset.mem_filter.mp hs
    obtain ⟨htP, hvt, hat⟩ := Finset.mem_filter.mp ht
    obtain ⟨hba, hbsv⟩ := Finset.mem_erase.mp hbs
    obtain ⟨hbv, hbs⟩ := Finset.mem_erase.mp hbsv
    obtain ⟨_, hbtv⟩ := Finset.mem_erase.mp hbt
    obtain ⟨_, hbt⟩ := Finset.mem_erase.mp hbtv
    have hse := triangle_eq_of_three (hcard s hsP) hvs has hbs hav.symm hbv.symm hba.symm
    have hte := triangle_eq_of_three (hcard t htP) hvt hat hbt hav.symm hbv.symm hba.symm
    exact hst (hse.trans hte.symm)
  have hlink : ((neighbors n P v).filter fun b => linkAdjacent P v a b) =
      (edgeFaces P (v, a)).biUnion (oppositeVertices v a) := by
    ext b
    constructor
    · intro hb
      obtain ⟨hbN, hab, t, ht, hvt, hat, hbt⟩ := Finset.mem_filter.mp hb
      have hbv : b ≠ v := (Finset.mem_filter.mp hbN).2.1
      refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hvt, hat⟩, ?_⟩
      exact Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_erase.mpr ⟨hbv, hbt⟩⟩
    · intro hb
      obtain ⟨t, ht, hbt⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨htP, hvt, hat⟩ := Finset.mem_filter.mp ht
      obtain ⟨hba, hbtv⟩ := Finset.mem_erase.mp hbt
      obtain ⟨hbv, hbt⟩ := Finset.mem_erase.mp hbtv
      refine Finset.mem_filter.mpr ⟨?_, hba.symm, t, htP, hvt, hat, hbt⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (hbounded t htP hbt), hbv, t, htP, hvt, hbt⟩
  rw [hlink, Finset.card_biUnion hdisjoint]
  calc
    (∑ t ∈ edgeFaces P (v, a), (oppositeVertices v a t).card) =
        ∑ _t ∈ edgeFaces P (v, a), 1 := Finset.sum_congr rfl hopposite
    _ = edgeCount P (v, a) := by simp [edgeCount]
    _ = 2 := htwo

theorem linkReach_mono_step (n : Nat) (P : Complex) (v a k : Nat) :
    linkReach n P v a k ⊆ linkReach n P v a (k + 1) := by
  intro x hx
  exact Finset.mem_union.mpr (Or.inl hx)

theorem start_mem_linkReach (n : Nat) (P : Complex) (v a k : Nat) :
    a ∈ linkReach n P v a k := by
  induction k with
  | zero => simp [linkReach]
  | succ k ih => exact linkReach_mono_step n P v a k ih

theorem linkReach_subset_neighbors {n : Nat} {P : Complex} {v a : Nat}
    (ha : a ∈ neighbors n P v) (k : Nat) :
    linkReach n P v a k ⊆ neighbors n P v := by
  induction k with
  | zero => simpa only [linkReach, Finset.singleton_subset_iff] using ha
  | succ k ih =>
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact ih hx
    · exact (Finset.mem_filter.mp hx).1

/-- The explicit link search stabilizes within the number of original
vertices. A nonstable step strictly increases its finite reached set. -/
theorem linkReach_stable {n : Nat} {P : Complex} {v a : Nat}
    (ha : a ∈ neighbors n P v) :
    linkReach n P v a (n + 1) = linkReach n P v a n := by
  have hgrowth (k : Nat) :
      linkReach n P v a (k + 1) = linkReach n P v a k ∨
        k + 2 ≤ (linkReach n P v a (k + 1)).card := by
    induction k with
    | zero =>
      by_cases heq : linkReach n P v a 1 = linkReach n P v a 0
      · exact Or.inl heq
      · right
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨linkReach_mono_step n P v a 0, Ne.symm heq⟩)
        have hcard : (linkReach n P v a 0).card = 1 := by simp [linkReach]
        omega
    | succ k ih =>
      rcases ih with hfixed | hlarge
      · left
        exact congrArg (linkStep n P v) hfixed
      · by_cases heq : linkReach n P v a (k + 2) = linkReach n P v a (k + 1)
        · exact Or.inl heq
        · right
          have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨linkReach_mono_step n P v a (k + 1), Ne.symm heq⟩)
          omega
  rcases hgrowth n with hfixed | hlarge
  · exact hfixed
  · have hsub : linkReach n P v a (n + 1) ⊆ Finset.range n :=
      (linkReach_subset_neighbors ha (n + 1)).trans (Finset.filter_subset _ _)
    have hbound := Finset.card_le_card hsub
    rw [Finset.card_range] at hbound
    omega

theorem linkReach_closed {n : Nat} {P : Complex} {v a : Nat}
    (ha : a ∈ neighbors n P v) {x y : Nat}
    (hx : x ∈ linkReach n P v a n) (hy : y ∈ neighbors n P v)
    (hxy : linkAdjacent P v x y) : y ∈ linkReach n P v a n := by
  have hnext : y ∈ linkReach n P v a (n + 1) :=
    Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hy, x, hx, hxy⟩))
  simpa only [linkReach_stable ha] using hnext

end Ununfoldability.Vertex.Minima.TriangulationSearch

namespace Ununfoldability.Vertex.Minima.FanTriangulation

open TriangulationSearch

theorem neighbors_nonempty {g : Incidence} (hw : g.WellFormed)
    (h9 : g.vertices ≤ 9) (v : Nat) (hv : v < g.vertices) :
    (neighbors g.vertices (complex g) v).Nonempty := by
  let incident := g.edges.filter fun e => e.1 == v || e.2 == v
  have hdegree : 3 ≤ incident.length := hw.minimum_degree ⟨v, hv⟩
  have hlen : 0 < incident.length := by omega
  let e := incident.getD 0 (0, 0)
  have hei : e ∈ incident := by
    change incident.getD 0 (0, 0) ∈ incident
    rw [List.getD_eq_getElem incident (0, 0) hlen]
    exact List.getElem_mem hlen
  obtain ⟨he, hend⟩ := List.mem_filter.mp hei
  have hends : e.1 = v ∨ e.2 = v := by simpa only [Bool.or_eq_true, beq_iff_eq] using hend
  have hbounds := hw.edge_endpoints he
  have htwo := original_edge_count_two hw h9 he
  obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < edgeCount (complex g) e)
  obtain ⟨ht, hut, hvt⟩ := Finset.mem_filter.mp ht
  rcases hends with hu | hv'
  · refine ⟨e.2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hbounds.2, ?_, t, ht, ?_, hvt⟩⟩
    · omega
    · simpa only [hu] using hut
  · refine ⟨e.1, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (lt_trans hbounds.1 hbounds.2), ?_, t, ht, ?_, hut⟩⟩
    · omega
    · simpa only [hv'] using hvt

/-- Rotation-connected triangle stars give the exact finite reachability
condition tested by `CyclicLinks`. -/
theorem all_neighbors_reached {g : Incidence} (hw : g.WellFormed) (h9 : g.vertices ≤ 9)
    {rotations : VertexRotations} (hr : IsRotationSystem g rotations)
    (v : Nat) (hv : v < g.vertices) (a b : Nat)
    (ha : a ∈ neighbors g.vertices (complex g) v)
    (hb : b ∈ neighbors g.vertices (complex g) v) :
    b ∈ linkReach g.vertices (complex g) v a g.vertices := by
  let R := linkReach g.vertices (complex g) v a g.vertices
  let Filled (t : Triangle) : Prop := ∀ x ∈ t, x ≠ v → x ∈ R
  have hfrom {w : Nat} (hwR : w ∈ R) {t : Triangle}
      (ht : t ∈ complex g) (hvt : v ∈ t) (hwt : w ∈ t) (hwv : w ≠ v) : Filled t := by
    intro x hxt hxv
    by_cases hxw : x = w
    · simpa only [hxw] using hwR
    have hxN : x ∈ neighbors g.vertices (complex g) v :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (complex_triangle_bounded hw ht hxt),
        hxv, t, ht, hvt, hxt⟩
    exact linkReach_closed ha hwR hxN ⟨Ne.symm hxw, t, ht, hvt, hwt, hxt⟩
  have hstep : ∀ s ∈ complex g, ∀ t ∈ complex g, v ∈ s → v ∈ t →
      (∃ w, w ≠ v ∧ w ∈ s ∧ w ∈ t) → (Filled s ↔ Filled t) := by
    intro s hs t ht hvs hvt ⟨w, hwv, hws, hwt⟩
    exact ⟨fun h => hfrom (h w hws hwv) ht hvt hwt hwv,
      fun h => hfrom (h w hwt hwv) hs hvs hws hwv⟩
  obtain ⟨_, hav, s, hs, hvs, has⟩ := Finset.mem_filter.mp ha
  obtain ⟨_, hbv, t, ht, hvt, hbt⟩ := Finset.mem_filter.mp hb
  have hstart : Filled s := hfrom (start_mem_linkReach _ _ _ _ _) hs hvs has hav
  have hfill := (star_predicate_constant hw h9 hr v hv Filled hstep hs ht hvs hvt).mp hstart
  exact hfill b hbt hbv

/-- The fan subdivision satisfies every ordinary local-cycle condition of
the finite triangulation census. -/
theorem cyclic_links {g : Incidence} (hw : g.WellFormed) (h9 : g.vertices ≤ 9)
    {rotations : VertexRotations} (hr : IsRotationSystem g rotations) :
    CyclicLinks g.vertices (complex g) := by
  intro v hv
  have hv' : v < g.vertices := Finset.mem_range.mp hv
  refine ⟨neighbors_nonempty hw h9 v hv', ?_, ?_⟩
  · intro a ha
    exact link_degree_two (complex_subset_triangles hw) (closed_edges hw h9) v hv' a ha
  · intro a ha b hb
    exact all_neighbors_reached hw h9 hr v hv' a b ha hb

end Ununfoldability.Vertex.Minima.FanTriangulation

end
