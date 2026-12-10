module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Arithmetic choices in the triangular-mantle support proof

These lemmas formalize the finite real-arithmetic and three-edge pigeonhole
steps in `docs/proof/edge/triangular-bipyramid-unfolding.md`.

Here `p` stands for pi. `s` is half the sum of the three apex angles, and
the other real variables are ordinary triangle corner angles. The geometric
height formulas, spatial three-ray angle bound, angle/side ordering, and
the construction of an actual `EdgeLayout` are not formalized in this file.
Consequently none of these declarations asserts a surface unfolding theorem.

This file is an uncompiled source draft. No Lean elaboration was run.
-/

namespace Ununfoldability.Edge.MantleSupportChoice

/-- The endpoint-height criterion for a fan supported at a base edge. -/
def EndpointWindow (p s a : ℝ) : Prop :=
  p / 2 ≤ a + s ∧ a + s ≤ 3 * p / 2

/-- With one bad base vertex, at least one of its two incident base edges
passes the endpoint-height test. The final hypothesis is the strict budget
left after removing the positive corner totals at the other two vertices. -/
theorem one_bad_endpoint_window {p s u v : ℝ}
    (hs : 0 ≤ s) (hu : 0 < u) (hu' : u < p)
    (hv : 0 < v) (hv' : v < p)
    (hbad : p < u + v) (hbudget : u + v + 2 * s < 3 * p) :
    EndpointWindow p s u ∨ EndpointWindow p s v := by
  unfold EndpointWindow
  by_cases hhalf : s ≤ p / 2
  · have huu : u + s ≤ 3 * p / 2 := by linarith
    have hvu : v + s ≤ 3 * p / 2 := by linarith
    by_cases hul : p / 2 ≤ u + s
    · exact Or.inl ⟨hul, huu⟩
    · exact Or.inr ⟨by linarith, hvu⟩
  · have hul : p / 2 ≤ u + s := by linarith
    have hvl : p / 2 ≤ v + s := by linarith
    by_cases huu : u + s ≤ 3 * p / 2
    · exact Or.inl ⟨hul, huu⟩
    · exact Or.inr ⟨hvl, by linarith⟩

/-- The exact total of all angles in the three triangular faces leaves at
least one base vertex with total corner angle at most pi. -/
theorem exists_good_base_vertex {p s x₀ x₁ x₂ : ℝ}
    (hs : 0 < s) (hsum : x₀ + x₁ + x₂ + 2 * s = 3 * p) :
    x₀ ≤ p ∨ x₁ ≤ p ∨ x₂ ≤ p := by
  by_cases h₀ : x₀ ≤ p
  · exact Or.inl h₀
  by_cases h₁ : x₁ ≤ p
  · exact Or.inr (Or.inl h₁)
  exact Or.inr (Or.inr (by linarith))

/-- Two bad base vertices force the total apex angle below pi. -/
theorem two_bad_halfangle {p s x₀ x₁ x₂ : ℝ}
    (h₀ : p < x₀) (h₁ : p < x₁) (h₂ : 0 < x₂)
    (hsum : x₀ + x₁ + x₂ + 2 * s = 3 * p) :
    2 * s < p := by
  linarith

/-- At a longest-spoke vertex, side/angle ordering bounds both incident
base angles by their partners. Triangle positivity then makes their sum
strictly smaller than pi. -/
theorem good_total_of_two_angle_orders {p u u' v v' : ℝ}
    (hu : u ≤ u') (hv : v ≤ v')
    (hu_sum : u + u' < p) (hv_sum : v + v' < p) :
    u + v < p := by
  linarith

/-- In the two-bad case, an angle opposite a largest spoke passes the
endpoint-height test. `horder` is the elementary consequence of triangle
angle/side ordering; `hpart` says its apex angle is part of the apex total. -/
theorem endpoint_window_of_ordered_triangle {p s a g : ℝ}
    (ha : a < p) (hs : 2 * s < p)
    (horder : p - g ≤ 2 * a) (hpart : g ≤ 2 * s) :
    EndpointWindow p s a := by
  constructor <;> linarith

/-- Two specified bad vertices cannot attain a maximal spoke length.
This isolates the finite maximum argument from the geometric proof that
a maximum-spoke vertex has a good corner total. -/
theorem third_spoke_is_largest {p r₀ r₁ r₂ x₀ x₁ : ℝ}
    (hbad₀ : p < x₀) (hbad₁ : p < x₁)
    (hmax₀ : r₁ ≤ r₀ → r₂ ≤ r₀ → x₀ < p)
    (hmax₁ : r₀ ≤ r₁ → r₂ ≤ r₁ → x₁ < p) :
    r₀ ≤ r₂ ∧ r₁ ≤ r₂ := by
  have h₀ : r₀ ≤ r₂ := by
    by_contra hn
    by_cases horder : r₁ ≤ r₀
    · have hgood := hmax₀ horder (by linarith)
      linarith
    · have hgood := hmax₁ (by linarith) (by linarith)
      linarith
  have h₁ : r₁ ≤ r₂ := by
    by_contra hn
    have hgood := hmax₁ (by linarith) (by linarith)
    linarith
  exact ⟨h₀, h₁⟩

/-- A support certificate names two of the three equatorial edges. -/
def TwoOfThree (P : Fin 3 → Prop) : Prop :=
  (P 0 ∧ P 1) ∨ (P 1 ∧ P 2) ∨ (P 2 ∧ P 0)

/-- The two triangular mantles have a common supported equatorial edge. -/
theorem common_supported_edge {P Q : Fin 3 → Prop}
    (hP : TwoOfThree P) (hQ : TwoOfThree Q) :
    ∃ i : Fin 3, P i ∧ Q i := by
  rcases hP with hP01 | hP12 | hP20
  · rcases hQ with hQ01 | hQ12 | hQ20
    · exact ⟨0, hP01.1, hQ01.1⟩
    · exact ⟨1, hP01.2, hQ12.1⟩
    · exact ⟨0, hP01.1, hQ20.2⟩
  · rcases hQ with hQ01 | hQ12 | hQ20
    · exact ⟨1, hP12.1, hQ01.2⟩
    · exact ⟨1, hP12.1, hQ12.1⟩
    · exact ⟨2, hP12.2, hQ20.1⟩
  · rcases hQ with hQ01 | hQ12 | hQ20
    · exact ⟨0, hP20.2, hQ01.1⟩
    · exact ⟨2, hP20.1, hQ12.2⟩
    · exact ⟨2, hP20.1, hQ20.1⟩

/-- The three sufficient support tests at an edge. `left` and `right` are
the total mantle angles at its endpoints; `a` and `b` are the corners in
the triangle incident with that edge. This is an arithmetic predicate.
The geometric height calculation relating it to a supporting fan is in
the proof note, not asserted as a Lean theorem here. -/
def SupportTest (p s left right a b : ℝ) : Prop :=
  (left ≤ p ∧ right ≤ p) ∨
  (right ≤ p ∧ EndpointWindow p s a) ∨
  (left ≤ p ∧ EndpointWindow p s b)

/-- Explicit angle data used by the complete finite support choice.

The six lower-case corner angles belong to triangles `XAB`, `XBC`, and
`XCA`. `s` is half their total angle at `X`; `rA,rB,rC` are spoke lengths.
The three `order` fields state the ordinary side/angle ordering for the
corresponding triangles. They do not assume that any support test passes.

This record is an arithmetic model. Constructing it from an actual
spatial mantle, proving the support-height tests, and gluing the rigid
face maps into an `EdgeLayout` are separate geometric obligations. -/
structure MantleAngleData (p : ℝ) where
  s rA rB rC : ℝ
  aAB bAB bBC cBC cCA aCA : ℝ
  p_pos : 0 < p
  s_pos : 0 < s
  s_le_p : s ≤ p
  rA_pos : 0 < rA
  rB_pos : 0 < rB
  rC_pos : 0 < rC
  aAB_pos : 0 < aAB
  bAB_pos : 0 < bAB
  bBC_pos : 0 < bBC
  cBC_pos : 0 < cBC
  cCA_pos : 0 < cCA
  aCA_pos : 0 < aCA
  triangleAB : aAB + bAB < p
  triangleBC : bBC + cBC < p
  triangleCA : cCA + aCA < p
  total : aAB + bAB + bBC + cBC + cCA + aCA + 2 * s = 3 * p
  orderAB : (rA ≤ rB → bAB ≤ aAB) ∧ (rB ≤ rA → aAB ≤ bAB)
  orderBC : (rB ≤ rC → cBC ≤ bBC) ∧ (rC ≤ rB → bBC ≤ cBC)
  orderCA : (rC ≤ rA → aCA ≤ cCA) ∧ (rA ≤ rC → cCA ≤ aCA)

namespace MantleAngleData

variable {p : ℝ} (m : MantleAngleData p)

def xA : ℝ := m.aAB + m.aCA
def xB : ℝ := m.bAB + m.bBC
def xC : ℝ := m.cBC + m.cCA

theorem xA_pos : 0 < m.xA := by
  dsimp [xA]
  linarith [m.aAB_pos, m.aCA_pos]

theorem xB_pos : 0 < m.xB := by
  dsimp [xB]
  linarith [m.bAB_pos, m.bBC_pos]

theorem xC_pos : 0 < m.xC := by
  dsimp [xC]
  linarith [m.cBC_pos, m.cCA_pos]

theorem corner_total : m.xA + m.xB + m.xC + 2 * m.s = 3 * p := by
  dsimp [xA, xB, xC]
  linarith [m.total]

theorem apexAB_le : p - m.aAB - m.bAB ≤ 2 * m.s := by
  linarith [m.total, m.triangleBC, m.triangleCA]

theorem apexBC_le : p - m.bBC - m.cBC ≤ 2 * m.s := by
  linarith [m.total, m.triangleAB, m.triangleCA]

theorem apexCA_le : p - m.cCA - m.aCA ≤ 2 * m.s := by
  linarith [m.total, m.triangleAB, m.triangleBC]

theorem maxA_good (hB : m.rB ≤ m.rA) (hC : m.rC ≤ m.rA) :
    m.xA < p := by
  dsimp [xA]
  exact good_total_of_two_angle_orders (m.orderAB.2 hB) (m.orderCA.1 hC)
    m.triangleAB (by linarith [m.triangleCA])

theorem maxB_good (hA : m.rA ≤ m.rB) (hC : m.rC ≤ m.rB) :
    m.xB < p := by
  dsimp [xB]
  exact good_total_of_two_angle_orders (m.orderAB.1 hA) (m.orderBC.2 hC)
    (by linarith [m.triangleAB]) m.triangleBC

theorem maxC_good (hA : m.rA ≤ m.rC) (hB : m.rB ≤ m.rC) :
    m.xC < p := by
  dsimp [xC]
  exact good_total_of_two_angle_orders (m.orderBC.1 hB) (m.orderCA.2 hA)
    (by linarith [m.triangleBC]) m.triangleCA

theorem window_at_A_of_bad (hA : p < m.xA) :
    EndpointWindow p m.s m.aAB ∨ EndpointWindow p m.s m.aCA := by
  apply one_bad_endpoint_window (le_of_lt m.s_pos) m.aAB_pos
    (by linarith [m.triangleAB, m.bAB_pos]) m.aCA_pos
    (by linarith [m.triangleCA, m.cCA_pos])
  · simpa only [xA] using hA
  · have h := m.corner_total
    have hb := m.xB_pos
    have hc := m.xC_pos
    dsimp [xA] at h
    linarith

theorem window_at_B_of_bad (hB : p < m.xB) :
    EndpointWindow p m.s m.bAB ∨ EndpointWindow p m.s m.bBC := by
  apply one_bad_endpoint_window (le_of_lt m.s_pos) m.bAB_pos
    (by linarith [m.triangleAB, m.aAB_pos]) m.bBC_pos
    (by linarith [m.triangleBC, m.cBC_pos])
  · simpa only [xB] using hB
  · have h := m.corner_total
    have ha := m.xA_pos
    have hc := m.xC_pos
    dsimp [xB] at h
    linarith

theorem window_at_C_of_bad (hC : p < m.xC) :
    EndpointWindow p m.s m.cBC ∨ EndpointWindow p m.s m.cCA := by
  apply one_bad_endpoint_window (le_of_lt m.s_pos) m.cBC_pos
    (by linarith [m.triangleBC, m.bBC_pos]) m.cCA_pos
    (by linarith [m.triangleCA, m.aCA_pos])
  · simpa only [xC] using hC
  · have h := m.corner_total
    have ha := m.xA_pos
    have hb := m.xB_pos
    dsimp [xC] at h
    linarith

def supportAB : Prop := SupportTest p m.s m.xA m.xB m.aAB m.bAB
def supportBC : Prop := SupportTest p m.s m.xB m.xC m.bBC m.cBC
def supportCA : Prop := SupportTest p m.s m.xC m.xA m.cCA m.aCA

/-- A corner opposite a longer spoke passes the endpoint support test
when the total apex angle is smaller than pi. -/
theorem window_of_corner_order {a b : ℝ} (hs : 2 * m.s < p)
    (hab : a + b < p) (hb : 0 < b) (horder : b ≤ a)
    (hpart : p - a - b ≤ 2 * m.s) : EndpointWindow p m.s a := by
  apply endpoint_window_of_ordered_triangle (g := p - a - b)
    (by linarith) hs (by linarith) hpart

theorem supports_of_bad_AB (hA : p < m.xA) (hB : p < m.xB)
    (hC : m.xC ≤ p) : m.supportBC ∧ m.supportCA := by
  have hs : 2 * m.s < p :=
    two_bad_halfangle hA hB m.xC_pos m.corner_total
  have hr : m.rA ≤ m.rC ∧ m.rB ≤ m.rC :=
    third_spoke_is_largest hA hB (fun hBA hCA => m.maxA_good hBA hCA)
      (fun hAB hCB => m.maxB_good hAB hCB)
  have hwB : EndpointWindow p m.s m.bBC :=
    m.window_of_corner_order hs m.triangleBC m.cBC_pos
      (m.orderBC.1 hr.2) m.apexBC_le
  have hwA : EndpointWindow p m.s m.aCA :=
    m.window_of_corner_order hs (by linarith [m.triangleCA]) m.cCA_pos
      (m.orderCA.2 hr.1) (by linarith [m.apexCA_le])
  exact ⟨Or.inr (Or.inl ⟨hC, hwB⟩), Or.inr (Or.inr ⟨hC, hwA⟩)⟩

theorem supports_of_bad_BC (hB : p < m.xB) (hC : p < m.xC)
    (hA : m.xA ≤ p) : m.supportCA ∧ m.supportAB := by
  have hs : 2 * m.s < p :=
    two_bad_halfangle hB hC m.xA_pos (by linarith [m.corner_total])
  have hr : m.rB ≤ m.rA ∧ m.rC ≤ m.rA :=
    third_spoke_is_largest hB hC (fun hCB hAB => m.maxB_good hAB hCB)
      (fun hBC hAC => m.maxC_good hAC hBC)
  have hwC : EndpointWindow p m.s m.cCA :=
    m.window_of_corner_order hs m.triangleCA m.aCA_pos
      (m.orderCA.1 hr.2) m.apexCA_le
  have hwB : EndpointWindow p m.s m.bAB :=
    m.window_of_corner_order hs (by linarith [m.triangleAB]) m.aAB_pos
      (m.orderAB.2 hr.1) (by linarith [m.apexAB_le])
  exact ⟨Or.inr (Or.inl ⟨hA, hwC⟩), Or.inr (Or.inr ⟨hA, hwB⟩)⟩

theorem supports_of_bad_CA (hC : p < m.xC) (hA : p < m.xA)
    (hB : m.xB ≤ p) : m.supportAB ∧ m.supportBC := by
  have hs : 2 * m.s < p :=
    two_bad_halfangle hC hA m.xB_pos (by linarith [m.corner_total])
  have hr : m.rC ≤ m.rB ∧ m.rA ≤ m.rB :=
    third_spoke_is_largest hC hA (fun hAC hBC => m.maxC_good hAC hBC)
      (fun hCA hBA => m.maxA_good hBA hCA)
  have hwA : EndpointWindow p m.s m.aAB :=
    m.window_of_corner_order hs m.triangleAB m.bAB_pos
      (m.orderAB.1 hr.2) m.apexAB_le
  have hwC : EndpointWindow p m.s m.cBC :=
    m.window_of_corner_order hs (by linarith [m.triangleBC]) m.bBC_pos
      (m.orderBC.2 hr.1) (by linarith [m.apexBC_le])
  exact ⟨Or.inr (Or.inl ⟨hB, hwA⟩), Or.inr (Or.inr ⟨hB, hwC⟩)⟩

/-- The complete arithmetic selection theorem: two distinct equatorial
edges pass the stated support tests. No geometric support or layout has
been assumed as a field of `MantleAngleData`. -/
theorem two_support_tests :
    (m.supportAB ∧ m.supportBC) ∨
    (m.supportBC ∧ m.supportCA) ∨
    (m.supportCA ∧ m.supportAB) := by
  by_cases hA : m.xA ≤ p
  · by_cases hB : m.xB ≤ p
    · by_cases hC : m.xC ≤ p
      · exact Or.inl ⟨Or.inl ⟨hA, hB⟩, Or.inl ⟨hB, hC⟩⟩
      · rcases m.window_at_C_of_bad (lt_of_not_ge hC) with hw | hw
        · exact Or.inl ⟨Or.inl ⟨hA, hB⟩, Or.inr (Or.inr ⟨hB, hw⟩)⟩
        · exact Or.inr (Or.inr
            ⟨Or.inr (Or.inl ⟨hA, hw⟩), Or.inl ⟨hA, hB⟩⟩)
    · by_cases hC : m.xC ≤ p
      · rcases m.window_at_B_of_bad (lt_of_not_ge hB) with hw | hw
        · exact Or.inr (Or.inr
            ⟨Or.inl ⟨hC, hA⟩, Or.inr (Or.inr ⟨hA, hw⟩)⟩)
        · exact Or.inr (Or.inl
            ⟨Or.inr (Or.inl ⟨hC, hw⟩), Or.inl ⟨hC, hA⟩⟩)
      · exact Or.inr (Or.inr
          (m.supports_of_bad_BC (lt_of_not_ge hB) (lt_of_not_ge hC) hA))
  · by_cases hB : m.xB ≤ p
    · by_cases hC : m.xC ≤ p
      · rcases m.window_at_A_of_bad (lt_of_not_ge hA) with hw | hw
        · exact Or.inl ⟨Or.inr (Or.inl ⟨hB, hw⟩), Or.inl ⟨hB, hC⟩⟩
        · exact Or.inr (Or.inl
            ⟨Or.inl ⟨hB, hC⟩, Or.inr (Or.inr ⟨hC, hw⟩)⟩)
      · exact Or.inl
          (m.supports_of_bad_CA (lt_of_not_ge hC) (lt_of_not_ge hA) hB)
    · by_cases hC : m.xC ≤ p
      · exact Or.inr (Or.inl
          (m.supports_of_bad_AB (lt_of_not_ge hA) (lt_of_not_ge hB) hC))
      · have h := m.corner_total
        have hs := m.s_pos
        have ha := lt_of_not_ge hA
        have hb := lt_of_not_ge hB
        have hc := lt_of_not_ge hC
        linarith

/-- Edge labels are `0=AB`, `1=BC`, and `2=CA`. -/
def supportedEdge (i : Fin 3) : Prop :=
  if i = 0 then m.supportAB else if i = 1 then m.supportBC else m.supportCA

theorem two_supported_edges : TwoOfThree m.supportedEdge := by
  simpa [TwoOfThree, supportedEdge] using m.two_support_tests

end MantleAngleData

/-- Two mantle angle records with the same equatorial labels have a
common edge passing their support tests. The pen-and-paper geometric
argument turns that choice into two opposite-half-plane fans. -/
theorem common_supported_edge_of_angle_data {p : ℝ}
    (m n : MantleAngleData p) :
    ∃ i : Fin 3, m.supportedEdge i ∧ n.supportedEdge i :=
  common_supported_edge m.two_supported_edges n.two_supported_edges

end Ununfoldability.Edge.MantleSupportChoice
