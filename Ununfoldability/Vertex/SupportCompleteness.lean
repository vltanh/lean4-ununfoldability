module

public import Ununfoldability.Vertex.ExposedVertices
public import Ununfoldability.Vertex.PlanarSupport
public import Ununfoldability.Vertex.SupportPairs

@[expose] public section

noncomputable section

/-!
# Two disjoint strict antipodal pairs on a finite planar hull

The exposure and perturbation lemmas make the strict-antipodal graph have no
isolated vertices and no common endpoint. The graph theorem then supplies
two disjoint pairs. For planar point sets the no-common-endpoint hypothesis
follows from a noncollinear triple through each vertex.

All support inequalities hold on the entire geometric convex hull. This
module does not identify the hull's cyclic order with the boundary order of
an arbitrary simple polygon; that separate polygonal-topology step is not
part of these statements.
-/

namespace Ununfoldability.Vertex

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Distinct generators uniquely maximizing and minimizing the same nonzero
functional on the whole convex hull. Changing the functional's sign reverses
the ordered endpoints, so the relation is symmetric. -/
def StrictAntipodalPair (s : Set E) (a b : E) : Prop :=
  a ∈ s ∧ b ∈ s ∧ a ≠ b ∧ ∃ f : StrongDual ℝ E, f ≠ 0 ∧
    (∀ x ∈ convexHull ℝ s, x ≠ a → f x < f a) ∧
    (∀ x ∈ convexHull ℝ s, x ≠ b → f b < f x)

theorem StrictAntipodalPair.symm {s : Set E} {a b : E}
    (h : StrictAntipodalPair s a b) : StrictAntipodalPair s b a := by
  obtain ⟨ha, hb, hab, f, hf, hmax, hmin⟩ := h
  refine ⟨hb, ha, hab.symm, -f, neg_ne_zero.mpr hf, ?_, ?_⟩
  · intro x hx hxb
    simpa using hmin x hx hxb
  · intro x hx hxa
    simpa using hmax x hx hxa

/-- The genuine strict-antipodal graph of a finite or infinite point set. -/
def strictAntipodalGraph (s : Set E) : SimpleGraph s where
  Adj a b := StrictAntipodalPair s a.val b.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

/-- The geometric graph argument, in any real normed space. The sandwich
condition supplies, at each vertex, one direction in which it is neither
extremum. All other directions and all strict support pairs are constructed. -/
theorem finite_extreme_set_two_disjoint_strict_pairs
    {s : Set E} (hs : s.Finite) (hcard : 4 ≤ s.ncard)
    (hextreme : ∀ a ∈ s, a ∈ (convexHull ℝ s).extremePoints ℝ)
    (hsandwich : ∀ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, ∃ f : StrongDual ℝ E,
      f b < f a ∧ f a < f c) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, ∃ d ∈ s,
      StrictAntipodalPair s a b ∧ StrictAntipodalPair s c d ∧
      a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  classical
  let : Fintype s := hs.fintype
  let graph := strictAntipodalGraph s
  have hsize : 4 ≤ Fintype.card s := by
    simpa only [← Nat.card_coe_set_eq s, Nat.card_eq_fintype_card] using hcard
  have hneighbor : ∀ a : s, ∃ b : s, graph.Adj a b := by
    intro a
    obtain ⟨u, hu, v, hv, f₀, hufa, _⟩ := hsandwich a a.property
    have hua : u ≠ a.val := by intro h; simp [h] at hufa
    obtain ⟨b, hb, hba, f, hf, hmax, hmin⟩ :=
      finite_extreme_incident_strict_antipodal hs (hextreme a a.property) ⟨u, hu, hua⟩
    exact ⟨⟨b, hb⟩, a.property, hb, hba.symm, f, hf, hmax, hmin⟩
  have hcenter : ∀ a : s, ∃ b c : s, graph.Adj b c ∧ b ≠ a ∧ c ≠ a := by
    intro a
    obtain ⟨u, hu, v, hv, f₀, hufa, hafv⟩ := hsandwich a a.property
    obtain ⟨lo, hlo, hi, hhi, hlohi, hloa, hhia, f, hf, hmin, hmax⟩ :=
      strict_antipodal_avoiding_of_sandwich hs hu hv f₀ hufa hafv
    refine ⟨⟨hi, hhi⟩, ⟨lo, hlo⟩, ?_, ?_, ?_⟩
    · exact ⟨hhi, hlo, hlohi.symm, f, hf, hmax, hmin⟩
    · intro h
      exact hhia (congrArg Subtype.val h)
    · intro h
      exact hloa (congrArg Subtype.val h)
  obtain ⟨a, b, c, d, hab, hcd, hac, had, hbc, hbd⟩ :=
    exists_disjoint_edges_of_no_common_endpoint graph hsize hneighbor hcenter
  exact ⟨a.val, a.property, b.val, b.property, c.val, c.property, d.val, d.property,
    hab, hcd, (fun h => hac (Subtype.ext h)), (fun h => had (Subtype.ext h)),
    (fun h => hbc (Subtype.ext h)), (fun h => hbd (Subtype.ext h))⟩

/-- Four or more extreme planar vertices, with a noncollinear triple through
each vertex, have four distinct vertices supporting two disjoint strict
antipodal pairs. The original face need not itself be convex: any region
contained in this vertex hull inherits the two support strips. -/
theorem finite_planar_extreme_set_two_disjoint_strict_pairs
    {s : Set (ℝ × ℝ)} (hs : s.Finite) (hcard : 4 ≤ s.ncard)
    (hextreme : ∀ a ∈ s, a ∈ (convexHull ℝ s).extremePoints ℝ)
    (hnoncollinear : ∀ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, planarArea a b c ≠ 0) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, ∃ d ∈ s,
      StrictAntipodalPair s a b ∧ StrictAntipodalPair s c d ∧
      a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  apply finite_extreme_set_two_disjoint_strict_pairs hs hcard hextreme
  intro a ha
  obtain ⟨b, hb, c, hc, harea⟩ := hnoncollinear a ha
  obtain ⟨f, hbfa, hafc⟩ := exists_sandwich_of_area_ne_zero harea
  exact ⟨b, hb, c, hc, f, hbfa, hafc⟩

/-- One noncollinear triple supplies a noncollinear triple through every
point of the plane, using two of the same three original vertices. -/
theorem noncollinear_triple_through_every_point
    {s : Set (ℝ × ℝ)}
    (htriple : ∃ u ∈ s, ∃ v ∈ s, ∃ w ∈ s, planarArea u v w ≠ 0)
    (a : ℝ × ℝ) : ∃ b ∈ s, ∃ c ∈ s, planarArea a b c ≠ 0 := by
  obtain ⟨u, hu, v, hv, w, hw, harea⟩ := htriple
  by_cases huv : planarArea a u v = 0
  · by_cases huw : planarArea a u w = 0
    · refine ⟨v, hv, w, hw, ?_⟩
      intro hvw
      have hid : planarArea u v w =
          planarArea a u v - planarArea a u w + planarArea a v w := by
        unfold planarArea
        ring
      exact harea (by rw [hid, huv, huw, hvw]; ring)
    · exact ⟨u, hu, w, hw, huw⟩
  · exact ⟨u, hu, v, hv, huv⟩

/-- Convenient finite planar hull form: four or more extreme vertices and
a single noncollinear triple suffice for two disjoint strict support pairs. -/
theorem finite_planar_noncollinear_set_two_disjoint_strict_pairs
    {s : Set (ℝ × ℝ)} (hs : s.Finite) (hcard : 4 ≤ s.ncard)
    (hextreme : ∀ a ∈ s, a ∈ (convexHull ℝ s).extremePoints ℝ)
    (htriple : ∃ u ∈ s, ∃ v ∈ s, ∃ w ∈ s, planarArea u v w ≠ 0) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, ∃ d ∈ s,
      StrictAntipodalPair s a b ∧ StrictAntipodalPair s c d ∧
      a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  exact finite_planar_extreme_set_two_disjoint_strict_pairs hs hcard hextreme
    (fun a _ => noncollinear_triple_through_every_point htriple a)

/-- Any prescribed pair of vertices of a nondegenerate triangle is a strict
support pair. The third vertex is placed strictly between its support lines. -/
theorem triangle_strict_support_pair {a b c : ℝ × ℝ}
    (harea : planarArea a b c ≠ 0) : StrictAntipodalPair {a, b, c} a b := by
  have hswap : planarArea c b a ≠ 0 := by
    have he : planarArea c b a = -planarArea a b c := by unfold planarArea; ring
    rw [he]
    exact neg_ne_zero.mpr harea
  obtain ⟨f, hbc, hca⟩ := exists_sandwich_of_area_ne_zero hswap
  have hba : f b < f a := hbc.trans hca
  refine ⟨by simp, by simp, ?_, f, ?_, ?_, ?_⟩
  · intro hab
    rw [hab] at hba
    exact (lt_irrefl _) hba
  · intro hz
    simp [hz] at hba
  · apply strict_maximum_on_convexHull f
    intro x hx hxa
    rcases hx with rfl | rfl | rfl
    · exact (hxa rfl).elim
    · exact hba
    · exact hca
  · apply strict_minimum_on_convexHull f
    intro x hx hxb
    rcases hx with rfl | rfl | rfl
    · exact hba
    · exact (hxb rfl).elim
    · exact hbc

/-- The three-pair conservative model is geometrically sound for every
nondegenerate triangular actual hull. Each pair supports the entire hull. -/
theorem triangle_all_three_strict_support_pairs {a b c : ℝ × ℝ}
    (harea : planarArea a b c ≠ 0) :
    StrictAntipodalPair {a, b, c} a b ∧
      StrictAntipodalPair {a, b, c} b c ∧
      StrictAntipodalPair {a, b, c} c a := by
  have hbc : planarArea b c a ≠ 0 := by
    have he : planarArea b c a = planarArea a b c := by unfold planarArea; ring
    rwa [he]
  have hca : planarArea c a b ≠ 0 := by
    have he : planarArea c a b = planarArea a b c := by unfold planarArea; ring
    rwa [he]
  have hsbc : ({b, c, a} : Set (ℝ × ℝ)) = {a, b, c} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hsca : ({c, a, b} : Set (ℝ × ℝ)) = {a, b, c} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  exact ⟨triangle_strict_support_pair harea,
    by simpa only [hsbc] using triangle_strict_support_pair hbc,
    by simpa only [hsca] using triangle_strict_support_pair hca⟩

end Ununfoldability.Vertex

end
