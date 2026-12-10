module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Tauto

@[expose] public section

/-!
# Two ingredients of conservative support-pair completeness

The first lemma is the graph-theoretic fact used to find two disjoint
antipodal pairs.  The second is the exact barycentric inequality ruling out
noninterleaving strict pairs on a convex quadrilateral.  Neither theorem
postulates that a support model is complete.
-/

namespace Ununfoldability.Vertex

/-- A graph on at least four vertices, without isolated vertices and without
a vertex common to every edge, contains two vertex-disjoint edges. -/
theorem exists_disjoint_edges_of_no_common_endpoint
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : 4 ≤ Fintype.card V)
    (hneighbor : ∀ v, ∃ w, G.Adj v w)
    (hcenter : ∀ v, ∃ a b, G.Adj a b ∧ a ≠ v ∧ b ≠ v) :
    ∃ a b c d, G.Adj a b ∧ G.Adj c d ∧
      a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  classical
  by_contra h
  have hmeet : ∀ {a b c d}, G.Adj a b → G.Adj c d →
      a = c ∨ a = d ∨ b = c ∨ b = d := by
    intro a b c d hab hcd
    by_contra hn
    have hn' : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by tauto
    exact h ⟨a, b, c, d, hab, hcd, hn'⟩
  have hn : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let a : V := Classical.choice hn
  obtain ⟨b, hab⟩ := hneighbor a
  have habne : a ≠ b := hab.ne
  obtain ⟨u, v, huv, hua, hva⟩ := hcenter a
  have hbc : ∃ c, G.Adj b c ∧ c ≠ a ∧ c ≠ b := by
    rcases hmeet hab huv with hau | hav | hbu | hbv
    · exact (hua hau.symm).elim
    · exact (hva hav.symm).elim
    · subst u
      exact ⟨v, huv, hva, huv.ne.symm⟩
    · subst v
      exact ⟨u, huv.symm, hua, huv.ne⟩
  obtain ⟨c, hbc, hca, hcb⟩ := hbc
  obtain ⟨u, v, huv, hub, hvb⟩ := hcenter b
  have hac : G.Adj a c := by
    rcases hmeet hab huv with hau | hav | hbu | hbv
    · subst u
      rcases hmeet hbc huv with hba | hbv | hca' | hcv
      · exact (habne hba.symm).elim
      · exact (hvb hbv.symm).elim
      · exact (hca hca').elim
      · simpa only [hcv] using huv
    · subst v
      rcases hmeet hbc huv with hbu | hba | hcu | hca'
      · exact (hub hbu.symm).elim
      · exact (habne hba.symm).elim
      · simpa only [hcu] using huv.symm
      · exact (hca hca').elim
    · exact (hub hbu.symm).elim
    · exact (hvb hbv.symm).elim
  have hcover : (Finset.univ : Finset V) ⊆ {a, b, c} := by
    intro x _
    by_contra hx
    have hx' : x ≠ a ∧ x ≠ b ∧ x ≠ c := by simpa using hx
    obtain ⟨y, hxy⟩ := hneighbor x
    rcases hmeet hxy hab with hxa | hxb | hya | hyb
    · exact hx'.1 hxa
    · exact hx'.2.1 hxb
    · subst y
      rcases hmeet hxy hbc with hxb | hxc | hab' | hac'
      · exact hx'.2.1 hxb
      · exact hx'.2.2 hxc
      · exact habne hab'
      · exact hca hac'.symm
    · subst y
      rcases hmeet hxy hac with hxa | hxc | hba | hbc'
      · exact hx'.1 hxa
      · exact hx'.2.2 hxc
      · exact habne hba.symm
      · exact hcb hbc'.symm
  have hc : Fintype.card V ≤ 3 := by
    calc
      Fintype.card V = (Finset.univ : Finset V).card := by simp
      _ ≤ ({a, b, c} : Finset V).card := Finset.card_le_card hcover
      _ ≤ 3 := Finset.card_le_three
  omega

/-- Exact normalized support-functional contradiction.  The equations are
the images of the same intersection point
`λ a + (1-λ)c = μ b + (1-μ)d` under two affine functionals: the first has
unique minimum at `a` and maximum at `b`, the second at `c` and `d`.
The strict interior values cannot satisfy both equations. -/
theorem incompatible_separated_strict_pairs
    {lam mu fc fd ga gb : ℝ}
    (hl0 : 0 < lam) (hl1 : lam < 1)
    (hm0 : 0 < mu) (hm1 : mu < 1)
    (_hfc0 : 0 < fc) (hfc1 : fc < 1)
    (hfd0 : 0 < fd) (_hfd1 : fd < 1)
    (_hga0 : 0 < ga) (hga1 : ga < 1)
    (hgb0 : 0 < gb) (_hgb1 : gb < 1)
    (hf : (1 - lam) * fc = mu + (1 - mu) * fd)
    (hg : lam * ga = mu * gb + (1 - mu)) : False := by
  have hleft : mu < 1 - lam := by
    have hp : 0 < (1 - mu) * fd := mul_pos (by linarith) hfd0
    have hq : 0 < (1 - lam) * (1 - fc) :=
      mul_pos (by linarith) (by linarith)
    nlinarith
  have hright : 1 - mu < lam := by
    have hp : 0 < mu * gb := mul_pos hm0 hgb0
    have hq : 0 < lam * (1 - ga) := mul_pos hl0 (by linarith)
    nlinarith
  linarith

end Ununfoldability.Vertex
