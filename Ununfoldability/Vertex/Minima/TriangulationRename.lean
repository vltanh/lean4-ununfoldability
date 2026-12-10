module

public import Ununfoldability.Vertex.Minima.FanLinks
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

noncomputable section

/-! Permutations transport all ordinary triangulation-search predicates.
The permutations preserve the full bounded label set, so neither missing
vertices nor extra vertices are introduced. -/

namespace Ununfoldability.Vertex.Minima.TriangulationSearch

/-- Extending a finite permutation to all natural-number labels introduces
no extra vertices and agrees with every label used by the triangle set. -/
theorem permutation_extension {n : Nat} {l : List Nat}
    (hl : l.Perm (List.range n)) :
    ∃ p : Equiv.Perm Nat,
      (∀ v < n, p v = l.getD v 0) ∧ (Finset.range n).image p = Finset.range n := by
  classical
  have hlength : l.length = n := by simpa using hl.length_eq
  have hnodup : l.Nodup := hl.nodup_iff.mpr (List.nodup_range (n := n))
  let f : Fin n → Nat := fun i => l.getD i.val 0
  have hf : Function.Injective f := by
    intro i j hij
    have hi : i.val < l.length := by omega
    have hj : j.val < l.length := by omega
    have hget : l.get ⟨i.val, hi⟩ = l.get ⟨j.val, hj⟩ := by
      change l.getD i.val 0 = l.getD j.val 0 at hij
      rw [List.getD_eq_getElem l 0 hi, List.getD_eq_getElem l 0 hj] at hij
      exact hij
    have heq := hnodup.injective_get hget
    exact Fin.ext (congrArg (fun k : Fin l.length => k.val) heq)
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair
    (fun i : Fin n => i.val) f Fin.val_injective hf
  have hagree : ∀ v < n, p v = l.getD v 0 := fun v hv => hp ⟨v, hv⟩
  refine ⟨p, hagree, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    have hwn := Finset.mem_range.mp hw
    rw [hagree w hwn]
    have hwl : w < l.length := by omega
    have hm : l.getD w 0 ∈ l := by
      simpa only [List.getD_eq_getElem l 0 hwl] using (List.getElem_mem hwl)
    exact Finset.mem_range.mpr (List.mem_range.mp (hl.mem_iff.mp hm))
  · simp only [Finset.card_image_of_injective _ p.injective, le_refl]

def permute (p : Equiv.Perm Nat) (T : Complex) : Complex :=
  T.image fun t => t.image p

theorem permute_mono (p : Equiv.Perm Nat) {P T : Complex} (h : P ⊆ T) :
    permute p P ⊆ permute p T := Finset.image_subset_image h

@[simp] theorem permute_symm (p : Equiv.Perm Nat) (T : Complex) :
    permute p.symm (permute p T) = T := by
  simp [permute, Finset.image_image, Function.comp_def]

@[simp] theorem permute_symm' (p : Equiv.Perm Nat) (T : Complex) :
    permute p (permute p.symm T) = T := by
  simpa using permute_symm p.symm T

@[simp] theorem permute_card (p : Equiv.Perm Nat) (T : Complex) :
    (permute p T).card = T.card :=
  Finset.card_image_of_injective _ (Finset.image_injective p.injective)

@[simp] theorem mem_image_perm (p : Equiv.Perm Nat) (s : Finset Nat) (v : Nat) :
    p v ∈ s.image p ↔ v ∈ s := by simp [Finset.mem_image, p.injective.eq_iff]

@[simp] theorem mem_permute (p : Equiv.Perm Nat) (T : Complex) (t : Triangle) :
    t.image p ∈ permute p T ↔ t ∈ T := by
  exact (Finset.image_injective p.injective).mem_finset_image

theorem perm_range_symm {n : Nat} {p : Equiv.Perm Nat}
    (hp : (Finset.range n).image p = Finset.range n) :
    (Finset.range n).image p.symm = Finset.range n := by
  have h := congrArg (fun s : Finset Nat => s.image p.symm) hp
  have hc : (p.symm : Nat → Nat) ∘ p = id := funext p.symm_apply_apply
  simpa only [Finset.image_image, hc, Finset.image_id] using h.symm

theorem perm_bounded_iff {n : Nat} {p : Equiv.Perm Nat}
    (hp : (Finset.range n).image p = Finset.range n) (v : Nat) :
    p v < n ↔ v < n := by
  rw [← Finset.mem_range, ← hp, mem_image_perm, Finset.mem_range]

theorem permute_triangles {n : Nat} {p : Equiv.Perm Nat} {T : Complex}
    (hp : (Finset.range n).image p = Finset.range n) (hT : T ⊆ triangles n) :
    permute p T ⊆ triangles n := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp (hT hs)
  apply Finset.mem_powersetCard.mpr
  refine ⟨?_, (Finset.card_image_of_injective _ p.injective).trans hcard⟩
  rw [← hp]
  exact Finset.image_subset_image hsub

theorem neighbors_permute {n : Nat} {p : Equiv.Perm Nat}
    (hp : (Finset.range n).image p = Finset.range n) (T : Complex) (v : Nat) :
    neighbors n (permute p T) (p v) = (neighbors n T v).image p := by
  ext w
  obtain ⟨u, rfl⟩ := p.surjective w
  rw [mem_image_perm]
  constructor
  · intro h
    obtain ⟨hub, hne, s, hs, hvs, hus⟩ := Finset.mem_filter.mp h
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ((perm_bounded_iff hp u).mp (Finset.mem_range.mp hub)),
        fun h => hne (congrArg p h), t, ht,
        (mem_image_perm p t v).mp hvs, (mem_image_perm p t u).mp hus⟩
  · intro h
    obtain ⟨hub, hne, t, ht, hvt, hut⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr ((perm_bounded_iff hp u).mpr (Finset.mem_range.mp hub)),
        fun h => hne (p.injective h), t.image p, (mem_permute p T t).mpr ht,
        (mem_image_perm p t v).mpr hvt, (mem_image_perm p t u).mpr hut⟩

theorem linkAdjacent_permute (p : Equiv.Perm Nat) (T : Complex) (v a b : Nat) :
    linkAdjacent (permute p T) (p v) (p a) (p b) ↔ linkAdjacent T v a b := by
  constructor
  · rintro ⟨hne, s, hs, hvs, has, hbs⟩
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨fun h => hne (congrArg p h), t, ht,
      (mem_image_perm p t v).mp hvs, (mem_image_perm p t a).mp has,
      (mem_image_perm p t b).mp hbs⟩
  · rintro ⟨hne, t, ht, hvt, hat, hbt⟩
    exact ⟨fun h => hne (p.injective h), t.image p, (mem_permute p T t).mpr ht,
      (mem_image_perm p t v).mpr hvt, (mem_image_perm p t a).mpr hat,
      (mem_image_perm p t b).mpr hbt⟩

theorem linkNeighbors_permute {n : Nat} {p : Equiv.Perm Nat}
    (hp : (Finset.range n).image p = Finset.range n) (T : Complex) (v a : Nat) :
    ((neighbors n (permute p T) (p v)).filter fun b =>
      linkAdjacent (permute p T) (p v) (p a) b) =
      ((neighbors n T v).filter fun b => linkAdjacent T v a b).image p := by
  rw [neighbors_permute hp, Finset.filter_image]
  congr 1
  ext b
  simp only [Finset.mem_filter, linkAdjacent_permute]

theorem linkReach_permute {n : Nat} {p : Equiv.Perm Nat}
    (hp : (Finset.range n).image p = Finset.range n) (T : Complex) (v a k : Nat) :
    linkReach n (permute p T) (p v) (p a) k = (linkReach n T v a k).image p := by
  induction k with
  | zero => simp only [linkReach, Finset.image_singleton]
  | succ k ih =>
    ext w
    obtain ⟨b, rfl⟩ := p.surjective w
    simp only [linkReach, linkStep, Finset.mem_union, Finset.mem_filter, ih,
      neighbors_permute hp, mem_image_perm]
    constructor
    · rintro (hb | ⟨hbN, z, hz, hzb⟩)
      · exact Or.inl hb
      · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hz
        exact Or.inr ⟨hbN, c, hc, (linkAdjacent_permute p T v c b).mp hzb⟩
    · rintro (hb | ⟨hbN, c, hc, hcb⟩)
      · exact Or.inl hb
      · exact Or.inr ⟨hbN, p c, (mem_image_perm p _ c).mpr hc,
          (linkAdjacent_permute p T v c b).mpr hcb⟩

theorem cyclicLinks_permute {n : Nat} {p : Equiv.Perm Nat} {T : Complex}
    (hp : (Finset.range n).image p = Finset.range n) (hlinks : CyclicLinks n T) :
    CyclicLinks n (permute p T) := by
  intro v hv
  obtain ⟨w, rfl⟩ := p.surjective v
  have hw : w ∈ Finset.range n := Finset.mem_range.mpr
    ((perm_bounded_iff hp w).mp (Finset.mem_range.mp hv))
  have hl := hlinks w hw
  refine ⟨?_, ?_, ?_⟩
  · rw [neighbors_permute hp]
    exact hl.1.image p
  · intro a ha
    obtain ⟨b, rfl⟩ := p.surjective a
    have hb : b ∈ neighbors n T w := by
      simpa only [neighbors_permute hp, mem_image_perm] using ha
    rw [linkNeighbors_permute hp, Finset.card_image_of_injective _ p.injective]
    exact hl.2.1 b hb
  · intro a ha b hb
    obtain ⟨a', rfl⟩ := p.surjective a
    obtain ⟨b', rfl⟩ := p.surjective b
    have ha' : a' ∈ neighbors n T w := by
      simpa only [neighbors_permute hp, mem_image_perm] using ha
    have hb' : b' ∈ neighbors n T w := by
      simpa only [neighbors_permute hp, mem_image_perm] using hb
    rw [linkReach_permute hp, mem_image_perm]
    exact hl.2.2 a' ha' b' hb'

theorem closed_permute {n : Nat} {p : Equiv.Perm Nat} {T : Complex}
    (hp : (Finset.range n).image p = Finset.range n)
    (hclosed : ∀ e ∈ allEdges n, edgeCount T e = 0 ∨ edgeCount T e = 2) :
    ∀ e ∈ allEdges n, edgeCount (permute p T) e = 0 ∨ edgeCount (permute p T) e = 2 := by
  intro e he
  obtain ⟨huv, hv⟩ := mem_allEdges.mp he
  let u := p.symm e.1
  let v := p.symm e.2
  have hu : u < n := (perm_bounded_iff hp u).mp (by simpa [u] using lt_trans huv hv)
  have hv' : v < n := (perm_bounded_iff hp v).mp (by simpa [v] using hv)
  have hne : u ≠ v := by
    intro h
    have hh := congrArg p h
    simp only [u, v, Equiv.apply_symm_apply] at hh
    omega
  have horiginal : orderedPair u v ∈ allEdges n := by
    apply mem_allEdges.mpr
    dsimp [orderedPair]
    omega
  have hcount : edgeCount (permute p T) e = edgeCount T (u, v) := by
    simpa only [permute, u, v, Equiv.apply_symm_apply, Prod.eta] using
      FanTriangulation.edgeCount_image p T u v
  rw [hcount]
  simpa only [edgeCount_ordered] using hclosed (orderedPair u v) horiginal

theorem orderedPair_image_mem (p : Equiv.Perm Nat) {s : Triangle} {u v : Nat}
    (hu : u ∈ s) (hv : v ∈ s) :
    (orderedPair (p u) (p v)).1 ∈ s.image p ∧
      (orderedPair (p u) (p v)).2 ∈ s.image p := by
  have hu' := (mem_image_perm p s u).mpr hu
  have hv' := (mem_image_perm p s v).mpr hv
  rcases le_total (p u) (p v) with h | h
  · simpa only [orderedPair, min_eq_left h, max_eq_right h] using And.intro hu' hv'
  · simpa only [orderedPair, min_eq_right h, max_eq_left h] using And.intro hv' hu'

theorem dualConnected_permute {n : Nat} {p : Equiv.Perm Nat} {T : Complex}
    (hp : (Finset.range n).image p = Finset.range n) (hdual : DualConnected n T) :
    DualConnected n (permute p T) := by
  intro Q hQT hQ hQne
  let Q' := permute p.symm Q
  have hsub : Q' ⊆ T := by
    simpa only [Q', permute_symm] using permute_mono p.symm hQT
  have hnonempty : Q'.Nonempty := hQ.image (fun t => t.image p.symm)
  have hne : Q' ≠ T := by
    intro he
    have hh := congrArg (permute p) he
    apply hQne
    simpa only [Q', permute_symm'] using hh
  obtain ⟨e, he, s, hs, t, ht, htQ, hus, hvs, hut, hvt⟩ := hdual Q' hsub hnonempty hne
  have hsQ : s.image p ∈ Q := by
    have hm := (mem_permute p Q' s).mpr hs
    simpa only [Q', permute_symm'] using hm
  have htQ' : t.image p ∉ Q := by
    intro hm
    apply htQ
    have hm' : t.image p ∈ permute p Q' := by simpa only [Q', permute_symm'] using hm
    exact (mem_permute p Q' t).mp hm'
  have hem := mem_allEdges.mp he
  have hu : p e.1 < n := (perm_bounded_iff hp e.1).mpr (lt_trans hem.1 hem.2)
  have hv : p e.2 < n := (perm_bounded_iff hp e.2).mpr hem.2
  have hneq : p e.1 ≠ p e.2 := fun h => (Nat.ne_of_lt hem.1) (p.injective h)
  have he' : orderedPair (p e.1) (p e.2) ∈ allEdges n := by
    apply mem_allEdges.mpr
    dsimp [orderedPair]
    omega
  have hsends := orderedPair_image_mem p hus hvs
  have htends := orderedPair_image_mem p hut hvt
  exact ⟨_, he', s.image p, hsQ, t.image p, (mem_permute p T t).mpr ht,
    htQ', hsends.1, hsends.2, htends.1, htends.2⟩

end Ununfoldability.Vertex.Minima.TriangulationSearch

end
