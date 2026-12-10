module

public import Ununfoldability.Vertex.Minima.FanLinks
public import Ununfoldability.Vertex.Minima.TriangulationDegree
public import Ununfoldability.Vertex.Minima.TriangulationRename
public import Ununfoldability.Vertex.Minima.TriangulationCells
public import Ununfoldability.Vertex.Minima.TriangulationData
public import Mathlib.Combinatorics.SimpleGraph.Matching

@[expose] public section

noncomputable section

/-!
# Normalizing a maximal vertex star

The local degree-two and connectivity conditions give a genuine cyclic
enumeration of each triangulated vertex link. This enumeration is extended
to a permutation of all original labels before invoking the normalized
finite census.
-/

namespace Ununfoldability.Vertex.Minima.TriangulationSearch

open Set
open scoped BigOperators

def linkGraph (n : Nat) (T : Complex) (v : Nat) :
    SimpleGraph ↥(neighbors n T v) where
  Adj a b := linkAdjacent T v a.val b.val
  symm.symm := by
    intro a b h
    obtain ⟨hne, t, ht, hv, ha, hb⟩ := h
    exact ⟨hne.symm, t, ht, hv, hb, ha⟩
  loopless.irrefl := by intro a h; exact h.1 rfl

instance (n : Nat) (T : Complex) (v : Nat) : DecidableRel (linkGraph n T v).Adj := by
  intro a b
  exact inferInstanceAs (Decidable (linkAdjacent T v a.val b.val))

theorem linkGraph_isCycles {n : Nat} {T : Complex} {v : Nat}
    (hdegree : ∀ a ∈ neighbors n T v,
      ((neighbors n T v).filter fun b => linkAdjacent T v a b).card = 2) :
    (linkGraph n T v).IsCycles := by
  classical
  intro a _
  obtain ⟨b, c, hbc, hset⟩ := Finset.card_eq_two.mp (hdegree a.val a.property)
  have hb : b ∈ (neighbors n T v).filter fun x => linkAdjacent T v a.val x := by
    rw [hset]
    simp
  have hc : c ∈ (neighbors n T v).filter fun x => linkAdjacent T v a.val x := by
    rw [hset]
    simp
  let b' : ↥(neighbors n T v) := ⟨b, (Finset.mem_filter.mp hb).1⟩
  let c' : ↥(neighbors n T v) := ⟨c, (Finset.mem_filter.mp hc).1⟩
  apply Set.ncard_eq_two.mpr
  refine ⟨b', c', fun h => hbc (congrArg Subtype.val h), ?_⟩
  ext x
  change linkAdjacent T v a.val x.val ↔ x ∈ ({b', c'} : Set ↥(neighbors n T v))
  have hx : x.val ∈ (neighbors n T v).filter (fun w => linkAdjacent T v a.val w) ↔
      x.val = b ∨ x.val = c := by rw [hset]; simp
  simpa only [Finset.mem_filter, x.property, true_and, Set.mem_insert_iff,
    Set.mem_singleton_iff, Subtype.ext_iff, b', c'] using hx

theorem linkGraph_reachable_of_linkReach {n : Nat} {T : Complex} {v : Nat}
    (a b : ↥(neighbors n T v)) (k : Nat)
    (hb : b.val ∈ linkReach n T v a.val k) : (linkGraph n T v).Reachable a b := by
  induction k generalizing b with
  | zero =>
    have he : b = a := Subtype.ext (by simpa only [linkReach, Finset.mem_singleton] using hb)
    subst b
    exact SimpleGraph.Reachable.rfl
  | succ k ih =>
    rcases Finset.mem_union.mp hb with hb | hb
    · exact ih b hb
    · obtain ⟨_, c, hc, hcb⟩ := Finset.mem_filter.mp hb
      let c' : ↥(neighbors n T v) :=
        ⟨c, linkReach_subset_neighbors a.property k hc⟩
      exact (ih c' hc).trans (show (linkGraph n T v).Adj c' b from hcb).reachable

/-- An ordinary cyclic listing, including the exact adjacency relation.
Its length is the number of original neighbors of the central vertex. -/
structure LinkCycle (n : Nat) (T : Complex) (v : Nat) where
  length : Nat
  three_le : 3 ≤ length
  order : Fin length ≃ ↥(neighbors n T v)
  adjacent_iff : ∀ i j : Fin length,
    linkAdjacent T v (order i).val (order j).val ↔
      j.val = (i.val + 1) % length ∨ i.val = (j.val + 1) % length

theorem LinkCycle.length_eq {n : Nat} {T : Complex} {v : Nat} (c : LinkCycle n T v) :
    c.length = (neighbors n T v).card := by
  simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_congr c.order

/-- A finite connected degree-two link is a single cycle. The standard
graph cycle theorem supplies a closed simple walk; all vertices occur
because the connected component is the entire link. -/
theorem exists_linkCycle {n : Nat} {T : Complex} {v : Nat}
    (hlinks : CyclicLinks n T) (hv : v < n) : Nonempty (LinkCycle n T v) := by
  classical
  have hl := hlinks v (Finset.mem_range.mpr hv)
  let G := linkGraph n T v
  have hcycles : G.IsCycles := linkGraph_isCycles hl.2.1
  have hconn (a b : ↥(neighbors n T v)) : G.Reachable a b :=
    linkGraph_reachable_of_linkReach a b n (hl.2.2 a.val a.property b.val b.property)
  obtain ⟨a, ha⟩ := hl.1
  let a' : ↥(neighbors n T v) := ⟨a, ha⟩
  have hn : (G.neighborSet a').Nonempty := by
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [hl.2.1 a ha]; decide :
      0 < ((neighbors n T v).filter fun b => linkAdjacent T v a b).card)
    exact ⟨⟨b, (Finset.mem_filter.mp hb).1⟩, (Finset.mem_filter.mp hb).2⟩
  obtain ⟨p, hp, hcover⟩ := hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := G.connectedComponentMk a') (by rfl) hn
  have hall (b : ↥(neighbors n T v)) : b ∈ p.support := by
    apply p.mem_verts_toSubgraph.mp
    rw [hcover]
    exact SimpleGraph.ConnectedComponent.sound (hconn b a')
  have hpositive : 0 < p.length := by have h3 := hp.three_le_length; omega
  have hinj : Function.Injective (fun i : Fin p.length => p.getVert i.val) := by
    intro i j hij
    apply Fin.ext
    exact hp.getVert_injOn' (by have hi := i.isLt; change i.val ≤ p.length - 1; omega)
      (by have hj := j.isLt; change j.val ≤ p.length - 1; omega) hij
  have hsurj : Function.Surjective (fun i : Fin p.length => p.getVert i.val) := by
    intro b
    obtain ⟨i, hi, hib⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (hall b)
    by_cases hilt : i < p.length
    · exact ⟨⟨i, hilt⟩, hi⟩
    · have hieq : i = p.length := by omega
      refine ⟨⟨0, hpositive⟩, ?_⟩
      simpa only [hieq, p.getVert_length, p.getVert_zero] using hi
  let e : Fin p.length ≃ ↥(neighbors n T v) := Equiv.ofBijective _ ⟨hinj, hsurj⟩
  have hwrap (i : Nat) (hi : i < p.length) :
      p.getVert (i + 1) = p.getVert ((i + 1) % p.length) := by
    by_cases hn : i + 1 < p.length
    · rw [Nat.mod_eq_of_lt hn]
    · have he : i + 1 = p.length := by omega
      rw [he, Nat.mod_self, p.getVert_length, p.getVert_zero]
  refine ⟨⟨p.length, hp.three_le_length, e, ?_⟩⟩
  intro i j
  change G.Adj (p.getVert i.val) (p.getVert j.val) ↔ _
  constructor
  · intro hij
    have hvis : p.getVert i.val ∈ p.toSubgraph.verts :=
      p.mem_verts_toSubgraph.mpr (p.getVert_mem_support i.val)
    have hsub := (hp.adj_toSubgraph_iff_of_isCycles hcycles hvis (p.getVert j.val)).mpr hij
    obtain ⟨k, hk, hkl⟩ := p.toSubgraph_adj_iff.mp hsub
    rw [hwrap k hkl] at hk
    have hnext : (k + 1) % p.length < p.length := Nat.mod_lt _ hpositive
    have hindex {a b : Nat} (ha : a < p.length) (hb : b < p.length)
        (heq : p.getVert a = p.getVert b) : a = b := by
      have he : (⟨a, ha⟩ : Fin p.length) = ⟨b, hb⟩ := hinj heq
      exact congrArg Fin.val he
    rcases Sym2.eq_iff.mp hk with ⟨hki, hkj⟩ | ⟨hkj, hki⟩
    · have hi := hindex hkl i.isLt hki
      have hj := hindex hnext j.isLt hkj
      exact Or.inl (by simpa only [hi] using hj.symm)
    · have hj := hindex hkl j.isLt hkj
      have hi := hindex hnext i.isLt hki
      exact Or.inr (by simpa only [hj] using hi.symm)
  · rintro (hj | hi)
    · rw [hj, ← hwrap i.val i.isLt]
      exact p.adj_getVert_succ i.isLt
    · rw [hi, ← hwrap j.val j.isLt]
      exact (p.adj_getVert_succ j.isLt).symm


def LinkCycle.list {n : Nat} {T : Complex} {v : Nat} (c : LinkCycle n T v) : List Nat :=
  List.ofFn fun i => (c.order i).val

@[simp] theorem LinkCycle.list_length {n : Nat} {T : Complex} {v : Nat}
    (c : LinkCycle n T v) : c.list.length = c.length := by simp [LinkCycle.list]

theorem LinkCycle.list_nodup {n : Nat} {T : Complex} {v : Nat}
    (c : LinkCycle n T v) : c.list.Nodup :=
  List.nodup_ofFn.mpr (fun _ _ h => c.order.injective (Subtype.ext h))

@[simp] theorem LinkCycle.mem_list {n : Nat} {T : Complex} {v w : Nat}
    (c : LinkCycle n T v) : w ∈ c.list ↔ w ∈ neighbors n T v := by
  rw [LinkCycle.list, List.mem_ofFn']
  constructor
  · rintro ⟨i, rfl⟩
    exact (c.order i).property
  · intro hw
    refine ⟨c.order.symm ⟨w, hw⟩, ?_⟩
    exact congrArg Subtype.val (c.order.apply_symm_apply ⟨w, hw⟩)

theorem LinkCycle.length_lt {n : Nat} {T : Complex} {v : Nat}
    (c : LinkCycle n T v) (hv : v < n) : c.length < n := by
  rw [c.length_eq]
  exact neighbors_card_lt hv

/-- Extend the center followed by its cyclic link to a permutation of all
bounded labels. The extra vertices are appended only after the entire star. -/
theorem LinkCycle.extending_permutation {n : Nat} {T : Complex} {v : Nat}
    (c : LinkCycle n T v) (hv : v < n) :
    ∃ p : Equiv.Perm Nat,
      (Finset.range n).image p = Finset.range n ∧ p 0 = v ∧
      ∀ i : Fin c.length, p (i.val + 1) = (c.order i).val := by
  classical
  let rest := Finset.range n \ insert v (neighbors n T v)
  let full := v :: (c.list ++ rest.toList)
  have hvnot : v ∉ neighbors n T v := by simp [neighbors]
  have hnondup : full.Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hvnot (c.mem_list.mp hm)
      · exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hm)).2 (by simp)
    · apply List.nodup_append'.mpr
      refine ⟨c.list_nodup, Finset.nodup_toList _, ?_⟩
      intro w hw hw'
      exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hw')).2
        (Finset.mem_insert_of_mem (c.mem_list.mp hw))
  have hperm : full.Perm (List.range n) := by
    apply List.perm_of_nodup_nodup_toFinset_eq hnondup (List.nodup_range (n := n))
    ext w
    simp only [List.mem_toFinset, full, List.mem_cons, List.mem_append,
      LinkCycle.mem_list, Finset.mem_toList, rest, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_range, List.mem_range]
    have hbound : w ∈ neighbors n T v → w < n :=
      fun h => Finset.mem_range.mp (Finset.mem_filter.mp h).1
    by_cases hwv : w = v
    · subst w
      simp [hv]
    · tauto
  obtain ⟨p, hp, hrange⟩ := permutation_extension hperm
  refine ⟨p, hrange, ?_, ?_⟩
  · exact (hp 0 (by omega)).trans rfl
  · intro i
    rw [hp (i.val + 1) (by have h := c.length_lt hv; have hi := i.isLt; omega)]
    change (c.list ++ rest.toList).getD i.val 0 = (c.order i).val
    rw [List.getD_append _ _ _ _ (by simpa only [c.list_length] using i.isLt)]
    rw [List.getD_eq_getElem c.list 0 (by simpa only [c.list_length] using i.isLt)]
    simp [LinkCycle.list]


theorem triangle_eq_three {t : Triangle} (hcard : t.card = 3)
    {u v w : Nat} (hu : u ∈ t) (hv : v ∈ t) (hw : w ∈ t)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) : t = {u, v, w} := by
  have hsub : ({u, v, w} : Triangle) ⊆ t := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  have hc : ({u, v, w} : Triangle).card = 3 := by simp [huv, huw, hvw]
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

theorem fan_successor_eq_mod {d i : Nat} (hi : i < d) :
    (if i + 1 = d then 1 else i + 2) = (i + 1) % d + 1 := by
  by_cases h : i + 1 = d
  · simp [h]
  · have hlt : i + 1 < d := by omega
    simp [h, Nat.mod_eq_of_lt hlt, Nat.add_assoc]

theorem LinkCycle.fan_triangle_image {n : Nat} {T : Complex} {v : Nat}
    (c : LinkCycle n T v) (p : Equiv.Perm Nat) (hp0 : p 0 = v)
    (hp : ∀ i : Fin c.length, p (i.val + 1) = (c.order i).val) (i : Fin c.length) :
    ({0, i.val + 1, if i.val + 1 = c.length then 1 else i.val + 2} : Triangle).image p =
      {v, (c.order i).val,
        (c.order ⟨(i.val + 1) % c.length, Nat.mod_lt _ (by have h := c.three_le; omega)⟩).val} := by
  rw [fan_successor_eq_mod i.isLt]
  simp only [Finset.image_insert, Finset.image_singleton, hp0, hp i,
    hp ⟨(i.val + 1) % c.length, Nat.mod_lt _ (by have h := c.three_le; omega)⟩]

/-- The entire original star is the image of the canonical fan, including
both directions of containment. This is stronger than merely choosing
some triangles incident with the central vertex. -/
theorem LinkCycle.vertexStar_image {n : Nat} {T : Complex} {v : Nat}
    (c : LinkCycle n T v) (hvalid : T ⊆ triangles n)
    (p : Equiv.Perm Nat) (hp0 : p 0 = v)
    (hp : ∀ i : Fin c.length, p (i.val + 1) = (c.order i).val) :
    vertexStar T v = permute p (fan c.length) := by
  have hpositive : 0 < c.length := by have h := c.three_le; omega
  ext t
  constructor
  · intro ht
    obtain ⟨htT, hvt⟩ := Finset.mem_filter.mp ht
    have htriangle := Finset.mem_powersetCard.mp (hvalid htT)
    have herase : (t.erase v).card = 2 := by
      rw [Finset.card_erase_of_mem hvt, htriangle.2]
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp herase
    have ha : a ∈ t.erase v := by rw [he]; simp
    have hb : b ∈ t.erase v := by rw [he]; simp
    obtain ⟨hav, hat⟩ := Finset.mem_erase.mp ha
    obtain ⟨hbv, hbt⟩ := Finset.mem_erase.mp hb
    have htset : t = {v, a, b} := by
      rw [← Finset.insert_erase hvt, he]
    have haN : a ∈ neighbors n T v := Finset.mem_filter.mpr
      ⟨htriangle.1 hat, hav, t, htT, hvt, hat⟩
    have hbN : b ∈ neighbors n T v := Finset.mem_filter.mpr
      ⟨htriangle.1 hbt, hbv, t, htT, hvt, hbt⟩
    let i := c.order.symm ⟨a, haN⟩
    let j := c.order.symm ⟨b, hbN⟩
    have hai : (c.order i).val = a := congrArg Subtype.val (c.order.apply_symm_apply ⟨a, haN⟩)
    have hbj : (c.order j).val = b := congrArg Subtype.val (c.order.apply_symm_apply ⟨b, hbN⟩)
    have hadj : linkAdjacent T v (c.order i).val (c.order j).val := by
      rw [hai, hbj]
      exact ⟨hab, t, htT, hvt, hat, hbt⟩
    rcases (c.adjacent_iff i j).mp hadj with hij | hji
    · apply Finset.mem_image.mpr
      refine ⟨_, Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr i.isLt, rfl⟩, ?_⟩
      rw [c.fan_triangle_image p hp0 hp i]
      have hn : (⟨(i.val + 1) % c.length, Nat.mod_lt _ hpositive⟩ : Fin c.length) = j :=
        Fin.ext hij.symm
      rw [hn, hai, hbj, htset]
    · apply Finset.mem_image.mpr
      refine ⟨_, Finset.mem_image.mpr ⟨j.val, Finset.mem_range.mpr j.isLt, rfl⟩, ?_⟩
      rw [c.fan_triangle_image p hp0 hp j]
      have hn : (⟨(j.val + 1) % c.length, Nat.mod_lt _ hpositive⟩ : Fin c.length) = i :=
        Fin.ext hji.symm
      rw [hn, hai, hbj, htset]
      ext k
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
  · intro ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
    let i' : Fin c.length := ⟨i, Finset.mem_range.mp hi⟩
    let j : Fin c.length := ⟨(i + 1) % c.length, Nat.mod_lt _ hpositive⟩
    have hadj := (c.adjacent_iff i' j).mpr (Or.inl rfl)
    obtain ⟨hne, t, ht, hvt, hit, hjt⟩ := hadj
    have hiv : (c.order i').val ≠ v := (Finset.mem_filter.mp (c.order i').property).2.1
    have hjv : (c.order j).val ≠ v := (Finset.mem_filter.mp (c.order j).property).2.1
    have htset := triangle_eq_three (Finset.mem_powersetCard.mp (hvalid ht)).2
      hvt hit hjt hiv.symm hjv.symm hne
    rw [c.fan_triangle_image p hp0 hp i']
    apply Finset.mem_filter.mpr
    exact ⟨htset ▸ ht, by simp⟩

theorem vertexStar_permute (p : Equiv.Perm Nat) (T : Complex) (v : Nat) :
    vertexStar (permute p T) (p v) = permute p (vertexStar T v) := by
  unfold vertexStar permute
  rw [Finset.filter_image]
  congr 1
  ext t
  simp only [Finset.mem_filter, mem_image_perm]

/-- A normalized maximal star is obtained by an actual permutation of all
original vertices. All search properties are transported with that same
permutation. -/
theorem normalized_represented {n : Nat} {T : Complex}
    (hn : 4 ≤ n) (hn' : n ≤ 9)
    (hvalid : T ⊆ triangles n)
    (hclosed : ∀ e ∈ allEdges n, edgeCount T e = 0 ∨ edgeCount T e = 2)
    (hdual : DualConnected n T) (hsize : T.card = 2 * n - 4)
    (hlinks : CyclicLinks n T) :
    CellComplex.Represented CellCensusData.Maps.maps
      (CellComplex.ofTriangles (Finset.range n) T) := by
  obtain ⟨v, hv, hmax, hdegree⟩ := maximal_degree_vertex hn hvalid hclosed hsize
  obtain ⟨c⟩ := exists_linkCycle hlinks hv
  obtain ⟨p, hrange, hp0, hp⟩ := c.extending_permutation hv
  have hqrange := perm_range_symm hrange
  have hqv : p.symm v = 0 := by rw [← hp0, Equiv.symm_apply_apply]
  have hstar : vertexStar (permute p.symm T) 0 = fan c.length := by
    have hs := vertexStar_permute p.symm T v
    rw [hqv, c.vertexStar_image hvalid p hp0 hp, permute_symm] at hs
    exact hs
  have hnewvalid : PartialValid n c.length (fan c.length) (permute p.symm T) := by
    refine ⟨permute_triangles hqrange hvalid, ?_, ?_, ?_⟩
    · intro e he
      rcases closed_permute hqrange hclosed e he with hz | htwo <;> omega
    · intro w hw
      have hbounded := (perm_bounded_iff hrange w).mpr (Finset.mem_range.mp hw)
      have hc : (neighbors n (permute p.symm T) w).card =
          (neighbors n T (p w)).card := by
        have he := congrArg Finset.card (neighbors_permute hqrange T (p w))
        simpa only [Equiv.symm_apply_apply, Finset.card_image_of_injective _ p.symm.injective]
          using he
      rw [hc, c.length_eq]
      exact hmax (p w) hbounded
    · intro t ht hzero
      rw [← hstar]
      exact Finset.mem_filter.mpr ⟨ht, hzero⟩
  have hseed : fan c.length ⊆ permute p.symm T := by
    rw [← hstar]
    exact Finset.filter_subset _ _
  have hdegree' : 6 * n - 12 ≤ n * c.length := by rwa [c.length_eq]
  have hnewsize : (permute p.symm T).card = 2 * n - 4 := (permute_card _ _).trans hsize
  obtain ⟨w, _, hwn, hws, hw⟩ := TriangulationData.normalized_census hn hn'
    (c.length_lt hv) hdegree' hseed hnewvalid (closed_permute hqrange hclosed)
    (dualConnected_permute hqrange hdual) hnewsize (cyclicLinks_permute hqrange hlinks)
  obtain ⟨C, hC, hiso⟩ := hw.cell_represented hwn hws hnewvalid.1
  refine ⟨C, hC, ?_⟩
  have hnormalize : CellComplex.Isomorphic (CellComplex.ofTriangles (Finset.range n) T)
      (CellComplex.ofTriangles (Finset.range n) (permute p.symm T)) := by
    refine ⟨p.symm, ?_⟩
    simp only [CellComplex.ofTriangles_rename, hqrange, permute]
  exact hnormalize.trans hiso

/-- The actual fan subdivision of every well-formed three-connected
incidence sphere with at most nine original vertices is represented in
the finite triangular cell census. -/
theorem fan_cell_represented {g : Incidence}
    (hw : g.WellFormed) (h9 : g.vertices ≤ 9) (hc : ThreeConnected g)
    {rotations : VertexRotations} (hr : IsRotationSystem g rotations) :
    CellComplex.Represented CellCensusData.Maps.maps
      (CellComplex.ofTriangles (Finset.range g.vertices) (FanTriangulation.complex g)) :=
  normalized_represented hc.1 h9 (FanTriangulation.complex_subset_triangles hw)
    (FanTriangulation.closed_edges hw h9)
    (FanTriangulation.dual_connected hw h9 hr
      (FanTriangulation.originalGraphConnected_of_threeConnected hc))
    (FanTriangulation.complex_card hw) (FanTriangulation.cyclic_links hw h9 hr)

end Ununfoldability.Vertex.Minima.TriangulationSearch

end
