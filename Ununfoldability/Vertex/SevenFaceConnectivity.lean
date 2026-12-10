module

public import Ununfoldability.Vertex.SevenFaceSurface
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Three-connectivity of the explicit seven-face graph

For every deletion of at most two vertices, a literal next-step table routes
all surviving vertices to a common surviving root in at most five steps.
Each step is separately checked against an original edge. The certificate
contains only vertex labels; its correctness and the graph-connectivity
conclusion are theorem proofs. The value 10 represents an absent deletion.

This is an uncompiled draft: no checker has been executed during drafting.
-/

namespace Ununfoldability.Vertex.SevenFace

open Minima

def deletionNext : Fin 11 → Fin 11 → Fin 10 → Fin 10 := ![
  ![
    ![0, 1, 6, 5, 3, 1, 1, 8, 5, 6],
    ![0, 1, 2, 4, 2, 3, 2, 4, 7, 6],
    ![0, 1, 2, 5, 3, 1, 1, 8, 5, 6],
    ![0, 1, 6, 3, 2, 1, 1, 8, 5, 6],
    ![0, 1, 6, 5, 4, 1, 1, 8, 5, 6],
    ![0, 1, 6, 4, 2, 5, 1, 9, 9, 6],
    ![0, 1, 4, 5, 3, 1, 6, 8, 5, 8],
    ![0, 1, 6, 5, 3, 1, 1, 7, 5, 6],
    ![0, 1, 6, 5, 3, 1, 1, 9, 8, 6],
    ![0, 1, 6, 5, 3, 1, 1, 8, 5, 9],
    ![0, 1, 6, 5, 3, 1, 1, 8, 5, 6]
  ],
  ![
    ![0, 1, 2, 4, 2, 3, 2, 4, 7, 6],
    ![0, 1, 0, 0, 2, 3, 2, 4, 5, 6],
    ![0, 1, 2, 0, 3, 3, 9, 4, 5, 7],
    ![0, 1, 0, 3, 2, 8, 2, 4, 7, 6],
    ![0, 1, 0, 0, 4, 3, 2, 9, 5, 6],
    ![0, 1, 0, 0, 2, 5, 2, 4, 7, 6],
    ![0, 1, 0, 0, 2, 3, 6, 4, 5, 7],
    ![0, 1, 0, 0, 2, 3, 2, 7, 5, 6],
    ![0, 1, 0, 0, 2, 3, 2, 4, 8, 6],
    ![0, 1, 0, 0, 2, 3, 2, 4, 5, 9],
    ![0, 1, 0, 0, 2, 3, 2, 4, 5, 6]
  ],
  ![
    ![0, 1, 2, 5, 3, 1, 1, 8, 5, 6],
    ![0, 1, 2, 0, 3, 3, 9, 4, 5, 7],
    ![0, 0, 2, 0, 3, 1, 1, 4, 5, 6],
    ![0, 0, 2, 3, 7, 1, 1, 8, 5, 6],
    ![0, 0, 2, 0, 4, 1, 1, 8, 5, 6],
    ![0, 0, 2, 0, 3, 5, 1, 4, 9, 6],
    ![0, 0, 2, 0, 3, 1, 6, 4, 5, 8],
    ![0, 0, 2, 0, 3, 1, 1, 7, 5, 6],
    ![0, 0, 2, 0, 3, 1, 1, 4, 8, 6],
    ![0, 0, 2, 0, 3, 1, 1, 4, 5, 9],
    ![0, 0, 2, 0, 3, 1, 1, 4, 5, 6]
  ],
  ![
    ![0, 1, 6, 3, 2, 1, 1, 8, 5, 6],
    ![0, 1, 0, 3, 2, 8, 2, 4, 7, 6],
    ![0, 0, 2, 3, 7, 1, 1, 8, 5, 6],
    ![0, 0, 0, 3, 2, 1, 1, 4, 5, 6],
    ![0, 0, 0, 3, 4, 1, 1, 8, 5, 6],
    ![0, 0, 0, 3, 2, 5, 1, 4, 9, 6],
    ![0, 0, 0, 3, 2, 1, 6, 4, 5, 8],
    ![0, 0, 0, 3, 2, 1, 1, 7, 5, 6],
    ![0, 0, 0, 3, 2, 1, 1, 4, 8, 6],
    ![0, 0, 0, 3, 2, 1, 1, 4, 5, 9],
    ![0, 0, 0, 3, 2, 1, 1, 4, 5, 6]
  ],
  ![
    ![0, 1, 6, 5, 4, 1, 1, 8, 5, 6],
    ![0, 1, 0, 0, 4, 3, 2, 9, 5, 6],
    ![0, 0, 2, 0, 4, 1, 1, 8, 5, 6],
    ![0, 0, 0, 3, 4, 1, 1, 8, 5, 6],
    ![0, 0, 0, 0, 4, 1, 1, 8, 5, 6],
    ![0, 0, 0, 0, 4, 5, 1, 9, 9, 6],
    ![0, 0, 0, 0, 4, 1, 6, 8, 5, 8],
    ![0, 0, 0, 0, 4, 1, 1, 7, 5, 6],
    ![0, 0, 0, 0, 4, 1, 1, 9, 8, 6],
    ![0, 0, 0, 0, 4, 1, 1, 8, 5, 9],
    ![0, 0, 0, 0, 4, 1, 1, 8, 5, 6]
  ],
  ![
    ![0, 1, 6, 4, 2, 5, 1, 9, 9, 6],
    ![0, 1, 0, 0, 2, 5, 2, 4, 7, 6],
    ![0, 0, 2, 0, 3, 5, 1, 4, 9, 6],
    ![0, 0, 0, 3, 2, 5, 1, 4, 9, 6],
    ![0, 0, 0, 0, 4, 5, 1, 9, 9, 6],
    ![0, 0, 0, 0, 2, 5, 1, 4, 9, 6],
    ![0, 0, 0, 0, 2, 5, 6, 4, 7, 7],
    ![0, 0, 0, 0, 2, 5, 1, 7, 9, 6],
    ![0, 0, 0, 0, 2, 5, 1, 4, 8, 6],
    ![0, 0, 0, 0, 2, 5, 1, 4, 7, 9],
    ![0, 0, 0, 0, 2, 5, 1, 4, 9, 6]
  ],
  ![
    ![0, 1, 4, 5, 3, 1, 6, 8, 5, 8],
    ![0, 1, 0, 0, 2, 3, 6, 4, 5, 7],
    ![0, 0, 2, 0, 3, 1, 6, 4, 5, 8],
    ![0, 0, 0, 3, 2, 1, 6, 4, 5, 8],
    ![0, 0, 0, 0, 4, 1, 6, 8, 5, 8],
    ![0, 0, 0, 0, 2, 5, 6, 4, 7, 7],
    ![0, 0, 0, 0, 2, 1, 6, 4, 5, 8],
    ![0, 0, 0, 0, 2, 1, 6, 7, 5, 8],
    ![0, 0, 0, 0, 2, 1, 6, 4, 8, 7],
    ![0, 0, 0, 0, 2, 1, 6, 4, 5, 9],
    ![0, 0, 0, 0, 2, 1, 6, 4, 5, 8]
  ],
  ![
    ![0, 1, 6, 5, 3, 1, 1, 7, 5, 6],
    ![0, 1, 0, 0, 2, 3, 2, 7, 5, 6],
    ![0, 0, 2, 0, 3, 1, 1, 7, 5, 6],
    ![0, 0, 0, 3, 2, 1, 1, 7, 5, 6],
    ![0, 0, 0, 0, 4, 1, 1, 7, 5, 6],
    ![0, 0, 0, 0, 2, 5, 1, 7, 9, 6],
    ![0, 0, 0, 0, 2, 1, 6, 7, 5, 8],
    ![0, 0, 0, 0, 2, 1, 1, 7, 5, 6],
    ![0, 0, 0, 0, 2, 1, 1, 7, 8, 6],
    ![0, 0, 0, 0, 2, 1, 1, 7, 5, 9],
    ![0, 0, 0, 0, 2, 1, 1, 7, 5, 6]
  ],
  ![
    ![0, 1, 6, 5, 3, 1, 1, 9, 8, 6],
    ![0, 1, 0, 0, 2, 3, 2, 4, 8, 6],
    ![0, 0, 2, 0, 3, 1, 1, 4, 8, 6],
    ![0, 0, 0, 3, 2, 1, 1, 4, 8, 6],
    ![0, 0, 0, 0, 4, 1, 1, 9, 8, 6],
    ![0, 0, 0, 0, 2, 5, 1, 4, 8, 6],
    ![0, 0, 0, 0, 2, 1, 6, 4, 8, 7],
    ![0, 0, 0, 0, 2, 1, 1, 7, 8, 6],
    ![0, 0, 0, 0, 2, 1, 1, 4, 8, 6],
    ![0, 0, 0, 0, 2, 1, 1, 4, 8, 9],
    ![0, 0, 0, 0, 2, 1, 1, 4, 8, 6]
  ],
  ![
    ![0, 1, 6, 5, 3, 1, 1, 8, 5, 9],
    ![0, 1, 0, 0, 2, 3, 2, 4, 5, 9],
    ![0, 0, 2, 0, 3, 1, 1, 4, 5, 9],
    ![0, 0, 0, 3, 2, 1, 1, 4, 5, 9],
    ![0, 0, 0, 0, 4, 1, 1, 8, 5, 9],
    ![0, 0, 0, 0, 2, 5, 1, 4, 7, 9],
    ![0, 0, 0, 0, 2, 1, 6, 4, 5, 9],
    ![0, 0, 0, 0, 2, 1, 1, 7, 5, 9],
    ![0, 0, 0, 0, 2, 1, 1, 4, 8, 9],
    ![0, 0, 0, 0, 2, 1, 1, 4, 5, 9],
    ![0, 0, 0, 0, 2, 1, 1, 4, 5, 9]
  ],
  ![
    ![0, 1, 6, 5, 3, 1, 1, 8, 5, 6],
    ![0, 1, 0, 0, 2, 3, 2, 4, 5, 6],
    ![0, 0, 2, 0, 3, 1, 1, 4, 5, 6],
    ![0, 0, 0, 3, 2, 1, 1, 4, 5, 6],
    ![0, 0, 0, 0, 4, 1, 1, 8, 5, 6],
    ![0, 0, 0, 0, 2, 5, 1, 4, 9, 6],
    ![0, 0, 0, 0, 2, 1, 6, 4, 5, 8],
    ![0, 0, 0, 0, 2, 1, 1, 7, 5, 6],
    ![0, 0, 0, 0, 2, 1, 1, 4, 8, 6],
    ![0, 0, 0, 0, 2, 1, 1, 4, 5, 9],
    ![0, 0, 0, 0, 2, 1, 1, 4, 5, 6]
  ]
]

def deletionRoot (a b : Fin 11) : Fin 10 :=
  if a.val ≠ 0 ∧ b.val ≠ 0 then 0 else
    if a.val ≠ 1 ∧ b.val ≠ 1 then 1 else 2

def deletionWalkEnd (a b : Fin 11) : Nat → Fin 10 → Fin 10
  | 0, u => u
  | n + 1, u => deletionWalkEnd a b n (deletionNext a b u)

theorem deletionNext_valid : ∀ (a b : Fin 11) (u : Fin 10),
    u.val ≠ a.val → u.val ≠ b.val →
      (deletionNext a b u).val ≠ a.val ∧
      (deletionNext a b u).val ≠ b.val ∧
      (deletionNext a b u = u ∨
        orderedPair u.val (deletionNext a b u).val ∈ surfaceIncidence.edges) := by
  decide

set_option maxRecDepth 8192 in
theorem deletionWalkEnd_five : ∀ (a b : Fin 11) (u : Fin 10),
    u.val ≠ a.val → u.val ≠ b.val →
      deletionWalkEnd a b 5 u = deletionRoot a b := by
  decide

private theorem deletionPair_exists (removed : Finset Nat) (hcard : removed.card ≤ 2) :
    ∃ a b : Fin 11, ∀ v : Fin 10,
      v.val ∈ removed ↔ v.val = a.val ∨ v.val = b.val := by
  classical
  let s := removed.filter fun v => v < 10
  have hs : s.card ≤ 2 :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans hcard
  by_cases hz : s.card = 0
  · have hempty : s = ∅ := Finset.card_eq_zero.mp hz
    refine ⟨10, 10, ?_⟩
    intro v
    have hnot : v.val ∉ removed := by
      intro hv
      have hv' : v.val ∈ s := Finset.mem_filter.mpr ⟨hv, v.isLt⟩
      rw [hempty] at hv'
      exact Finset.notMem_empty _ hv'
    change v.val ∈ removed ↔ v.val = 10 ∨ v.val = 10
    simp [hnot, ne_of_lt v.isLt]
  · by_cases ho : s.card = 1
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp ho
      have haMem : a ∈ s := ha.symm ▸ Finset.mem_singleton_self a
      have haBound : a < 10 := (Finset.mem_filter.mp haMem).2
      refine ⟨⟨a, by omega⟩, ⟨a, by omega⟩, ?_⟩
      intro v
      change v.val ∈ removed ↔ v.val = a ∨ v.val = a
      have hmem : v.val ∈ removed ↔ v.val ∈ s := by simp [s, v.isLt]
      rw [hmem, ha]
      simp
    · have ht : s.card = 2 := by omega
      obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp ht
      have haMem : a ∈ s := by rw [hab]; simp
      have hbMem : b ∈ s := by rw [hab]; simp
      have haBound : a < 10 := (Finset.mem_filter.mp haMem).2
      have hbBound : b < 10 := (Finset.mem_filter.mp hbMem).2
      refine ⟨⟨a, by omega⟩, ⟨b, by omega⟩, ?_⟩
      intro v
      change v.val ∈ removed ↔ v.val = a ∨ v.val = b
      have hmem : v.val ∈ removed ↔ v.val ∈ s := by simp [s, v.isLt]
      rw [hmem, hab]
      simp

private theorem deletionWalk_reachable (removed : Finset Nat) (a b : Fin 11)
    (hremoved : ∀ v : Fin 10, v.val ∈ removed ↔ v.val = a.val ∨ v.val = b.val)
    (n : Nat) (u : Fin 10) (hua : u.val ≠ a.val) (hub : u.val ≠ b.val) :
    Relation.ReflTransGen (adjacentAway surfaceIncidence removed)
      u.val (deletionWalkEnd a b n u).val := by
  induction n generalizing u with
  | zero => exact .refl
  | succ n ih =>
      obtain ⟨hva, hvb, hstep⟩ := deletionNext_valid a b u hua hub
      have huRemoved : u.val ∉ removed := by
        intro h
        exact ((hremoved u).mp h).elim hua hub
      have hvRemoved : (deletionNext a b u).val ∉ removed := by
        intro h
        exact ((hremoved (deletionNext a b u)).mp h).elim hva hvb
      have hwalk : Relation.ReflTransGen (adjacentAway surfaceIncidence removed)
          u.val (deletionNext a b u).val := by
        rcases hstep with heq | hedge
        · rw [heq]
        · exact .single ⟨u.isLt, (deletionNext a b u).isLt,
            huRemoved, hvRemoved, hedge⟩
      exact hwalk.trans (ih (deletionNext a b u) hva hvb)

private theorem adjacentAway_seven_symm {removed : Finset Nat} {u v : Nat}
    (h : adjacentAway surfaceIncidence removed u v) :
    adjacentAway surfaceIncidence removed v u := by
  rcases h with ⟨hu, hv, huRemoved, hvRemoved, he⟩
  refine ⟨hv, hu, hvRemoved, huRemoved, ?_⟩
  simpa only [orderedPair, Nat.min_comm, Nat.max_comm] using he

private theorem adjacentAway_path_symm {removed : Finset Nat} {u v : Nat}
    (h : Relation.ReflTransGen (adjacentAway surfaceIncidence removed) u v) :
    Relation.ReflTransGen (adjacentAway surfaceIncidence removed) v u := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
      exact (Relation.ReflTransGen.single (adjacentAway_seven_symm hstep)).trans ih

theorem surfaceIncidence_threeConnected : ThreeConnected surfaceIncidence := by
  refine ⟨by decide, ?_⟩
  intro removed hcard u hu huRemoved v hv hvRemoved
  obtain ⟨a, b, hremoved⟩ := deletionPair_exists removed hcard
  let u' : Fin 10 := ⟨u, hu⟩
  let v' : Fin 10 := ⟨v, hv⟩
  have hua : u'.val ≠ a.val := fun h => huRemoved ((hremoved u').mpr (Or.inl h))
  have hub : u'.val ≠ b.val := fun h => huRemoved ((hremoved u').mpr (Or.inr h))
  have hva : v'.val ≠ a.val := fun h => hvRemoved ((hremoved v').mpr (Or.inl h))
  have hvb : v'.val ≠ b.val := fun h => hvRemoved ((hremoved v').mpr (Or.inr h))
  have hpathU := deletionWalk_reachable removed a b hremoved 5 u' hua hub
  have hpathV := deletionWalk_reachable removed a b hremoved 5 v' hva hvb
  rw [deletionWalkEnd_five a b u' hua hub] at hpathU
  rw [deletionWalkEnd_five a b v' hva hvb] at hpathV
  exact hpathU.trans (adjacentAway_path_symm hpathV)

end Ununfoldability.Vertex.SevenFace

end
