module

public import Ununfoldability.Vertex.SupportStrip
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.Homeomorph.Defs

@[expose] public section

noncomputable section

/-!
# The seven-face example: an algebraic obstruction at a `Y` hinge

The fixed face is the actual concave kite with vertices
`(0,4√43), (-5,-√43), (0,0), (5,-√43)`.  The moving face is allowed to
be any regular closed region containing the three indicated original
boundary segments of the pentagon.  Every rotation about the common
origin forces overlap of the two topological interiors.

The proof covers the continuum of rotations by polynomial inequalities.
It does not sample angles, assume an angle comparison, or replace
interior overlap by crossing of unrelated boundary points.  In particular,
the final crossing is converted to interior overlap using regular closure.
This file is an uncompiled draft.
-/

namespace Ununfoldability.Vertex.SevenFace

open Set

def kiteHeight : ℝ := Real.sqrt 43

theorem kiteHeight_sq : kiteHeight ^ 2 = 43 := by
  exact Real.sq_sqrt (by norm_num)

theorem six_lt_kiteHeight : 6 < kiteHeight := by
  have hn : 0 ≤ kiteHeight := Real.sqrt_nonneg _
  have hs := kiteHeight_sq
  nlinarith

theorem kiteHeight_pos : 0 < kiteHeight := lt_trans (by norm_num) six_lt_kiteHeight

/-- The two closed triangles forming the intact light quadrilateral. -/
def kiteRegion : Set Plane :=
  {p | -kiteHeight * |p.1| ≤ 5 * p.2 ∧
    p.2 + kiteHeight * |p.1| ≤ 4 * kiteHeight}

/-- The closed cone omitted by the kite at its reflex corner. -/
def missingCone : Set Plane := {p | kiteHeight * |p.1| ≤ -5 * p.2}

theorem mem_interior_kite_of_strict {p : Plane}
    (hl : -kiteHeight * |p.1| < 5 * p.2)
    (hu : p.2 + kiteHeight * |p.1| < 4 * kiteHeight) :
    p ∈ interior kiteRegion := by
  let U : Set Plane := {q | -kiteHeight * |q.1| < 5 * q.2 ∧
    q.2 + kiteHeight * |q.1| < 4 * kiteHeight}
  have ho : IsOpen U := by
    exact (isOpen_lt (f := fun q : Plane => -kiteHeight * |q.1|)
      (g := fun q : Plane => 5 * q.2) (by fun_prop) (by fun_prop)).inter
      (isOpen_lt (f := fun q : Plane => q.2 + kiteHeight * |q.1|)
        (by fun_prop) continuous_const)
  have hsub : U ⊆ kiteRegion := fun _ h => ⟨h.1.le, h.2.le⟩
  exact interior_maximal hsub ho ⟨hl, hu⟩

theorem horizontal_mem_interior_kite {x : ℝ} (hx : -4 < x) (hx' : x < 0) :
    (x, 0) ∈ interior kiteRegion := by
  apply mem_interior_kite_of_strict
  · simp only [Prod.fst, Prod.snd, abs_of_neg hx']
    nlinarith [mul_pos kiteHeight_pos (neg_pos.mpr hx')]
  · simp only [Prod.fst, Prod.snd, abs_of_neg hx']
    nlinarith [mul_pos kiteHeight_pos (by linarith : 0 < x + 4)]

/-- An actual point of a regular closed face inside an open face interior
forces overlap of interiors, even when the witness lies on a boundary edge. -/
theorem interior_overlap_of_mem_regularClosed {A B : Set Plane} {p : Plane}
    (hB : closure (interior B) = B) (hpA : p ∈ interior A) (hpB : p ∈ B) :
    (interior A ∩ interior B).Nonempty := by
  have hp : p ∈ closure (interior B) := hB.symm ▸ hpB
  exact mem_closure_iff.mp hp _ isOpen_interior hpA

theorem regularClosed_image (e : Plane ≃ₜ Plane) {B : Set Plane}
    (hB : closure (interior B) = B) :
    closure (interior (e '' B)) = e '' B := by
  rw [← e.image_interior, ← e.image_closure, hB]

/-- A boundary ray of any disjoint regular closed face must fit in the
closed missing cone.  The chosen small point also stays below the far
boundary of the kite. -/
theorem ray_mem_missingCone_of_disjoint {B : Set Plane} {q : Plane}
    (hB : closure (interior B) = B)
    (hsegment : segment ℝ (0 : Plane) q ⊆ B)
    (hdis : Disjoint (interior kiteRegion) (interior B)) :
    q ∈ missingCone := by
  by_contra hq
  have hstrict : -kiteHeight * |q.1| < 5 * q.2 := by
    change ¬ kiteHeight * |q.1| ≤ -5 * q.2 at hq
    linarith
  let den : ℝ := |q.2| + kiteHeight * |q.1| + kiteHeight
  let t : ℝ := kiteHeight / den
  have hden : 0 < den := by
    dsimp [den]
    exact add_pos_of_nonneg_of_pos
      (add_nonneg (abs_nonneg _) (mul_nonneg kiteHeight_pos.le (abs_nonneg _))) kiteHeight_pos
  have ht : 0 < t := div_pos kiteHeight_pos hden
  have ht1 : t ≤ 1 := by
    apply (div_le_one hden).mpr
    dsimp [den]
    nlinarith [abs_nonneg q.2, mul_nonneg kiteHeight_pos.le (abs_nonneg q.1)]
  have htd : t * den = kiteHeight := by
    dsimp [t]
    exact div_mul_cancel₀ _ (ne_of_gt hden)
  have habs : |t * q.1| = t * |q.1| := by rw [abs_mul, abs_of_pos ht]
  have hpB : t • q ∈ B := by
    apply hsegment
    refine ⟨1 - t, t, by linarith, ht.le, by ring, ?_⟩
    simp
  have hpH : t • q ∈ interior kiteRegion := by
    apply mem_interior_kite_of_strict
    · change -kiteHeight * |t * q.1| < 5 * (t * q.2)
      rw [habs]
      nlinarith [mul_pos ht (by linarith : 0 < 5 * q.2 + kiteHeight * |q.1|)]
    · change t * q.2 + kiteHeight * |t * q.1| < 4 * kiteHeight
      rw [habs]
      have hq2 : q.2 ≤ |q.2| := le_abs_self _
      have hmul := mul_le_mul_of_nonneg_left hq2 ht.le
      have hsmall := mul_pos ht kiteHeight_pos
      dsimp [den] at htd
      nlinarith
  obtain ⟨p, hp₁, hp₂⟩ := interior_overlap_of_mem_regularClosed hB hpH hpB
  exact Set.disjoint_left.mp hdis hp₁ hp₂

def pentagonX : Plane := (-2, -8)
def pentagonZ : Plane := (9, -9)
def pentagonW : Plane := (-4, 0)

theorem rotate_zero (d : SupportDirection) : d.rotate (0 : Plane) = 0 := by
  ext <;> simp [SupportDirection.rotate]

theorem rotate_combo (d : SupportDirection) (a b : ℝ) (p q : Plane) :
    d.rotate (a • p + b • q) = a • d.rotate p + b • d.rotate q := by
  apply Prod.ext <;> dsimp [SupportDirection.rotate] <;> ring

theorem rotate_segment_subset (d : SupportDirection) {B : Set Plane} {p q : Plane}
    (h : segment ℝ p q ⊆ B) :
    segment ℝ (d.rotate p) (d.rotate q) ⊆ d.rotation '' B := by
  rintro z ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨a • p + b • q, h ⟨a, b, ha, hb, hab, rfl⟩, ?_⟩
  exact rotate_combo d a b p q

/-- Fitting both incident rays forces a strictly clockwise rotation, with
the stronger algebraic bound `2*d.y < d.x`. -/
theorem fitted_rotation_bounds (d : SupportDirection)
    (hX : d.rotate pentagonX ∈ missingCone)
    (hZ : d.rotate pentagonZ ∈ missingCone) :
    0 < d.x ∧ 0 < d.y ∧ 2 * d.y < d.x := by
  dsimp [missingCone, SupportDirection.rotate, pentagonX] at hX
  dsimp [missingCone, SupportDirection.rotate, pentagonZ] at hZ
  have hX₁ : d.x * (-2) + d.y * (-8) = -2 * d.x - 8 * d.y := by ring
  have hX₂ : -5 * (-d.y * (-2) + d.x * (-8)) = 40 * d.x - 10 * d.y := by ring
  have hZ₁ : d.x * 9 + d.y * (-9) = 9 * d.x - 9 * d.y := by ring
  have hZ₂ : -5 * (-d.y * 9 + d.x * (-9)) = 45 * d.y + 45 * d.x := by ring
  rw [hX₁, hX₂] at hX
  rw [hZ₁, hZ₂] at hZ
  have hx0 : 0 ≤ 40 * d.x - 10 * d.y :=
    le_trans (mul_nonneg kiteHeight_pos.le (abs_nonneg _)) hX
  have hz0 : 0 ≤ 45 * d.y + 45 * d.x :=
    le_trans (mul_nonneg kiteHeight_pos.le (abs_nonneg _)) hZ
  have hx : 0 < d.x := by
    by_contra hn
    have hxn : d.x ≤ 0 := le_of_not_gt hn
    have hxe : d.x = 0 := by linarith
    have hye : d.y = 0 := by linarith
    nlinarith [d.unit]
  have hz' : kiteHeight * (9 * d.x - 9 * d.y) ≤
      45 * d.y + 45 * d.x :=
    le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) kiteHeight_pos.le) hZ
  have hy : 0 < d.y := by
    by_contra hn
    have hyn : d.y ≤ 0 := le_of_not_gt hn
    have hpos := mul_pos (show 0 < kiteHeight - 5 by linarith [six_lt_kiteHeight]) hx
    have hneg := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ kiteHeight + 5 by linarith [kiteHeight_pos]) hyn
    nlinarith
  have hx' : kiteHeight * (2 * d.x + 8 * d.y) ≤
      40 * d.x - 10 * d.y := by
    have hn := neg_le_abs (-2 * d.x - 8 * d.y)
    have hm := mul_le_mul_of_nonneg_left hn kiteHeight_pos.le
    nlinarith
  have hg := mul_pos (sub_pos.mpr six_lt_kiteHeight)
    (show 0 < 2 * d.x + 8 * d.y by linarith)
  exact ⟨hx, hy, by nlinarith⟩

/-- The key strict inequality is obtained by squaring once: its excess is
`d.y * (8*d.x - 15*d.y)`, which is positive. -/
theorem fitted_rotation_denominator (d : SupportDirection)
    (hx : 0 < d.x) (hy : 0 < d.y) (hxy : 2 * d.y < d.x) :
    4 < 4 * d.x + d.y := by
  have hprod := mul_pos hy (show 0 < 8 * d.x - 15 * d.y by linarith)
  have hu := d.unit
  nlinarith

/-- The rotated original edge meets the open horizontal interval inside
the kite.  This is an exact formula for the crossing, not numerical sampling. -/
theorem fitted_edge_crosses_kite (d : SupportDirection)
    (hx : 0 < d.x) (hy : 0 < d.y) (hxy : 2 * d.y < d.x) :
    ∃ p, p ∈ segment ℝ (d.rotate pentagonW) (d.rotate pentagonX) ∧
      p ∈ interior kiteRegion := by
  let den : ℝ := 4 * d.x + d.y
  let t : ℝ := 2 * d.y / den
  have hden4 : 4 < den := fitted_rotation_denominator d hx hy hxy
  have hden : 0 < den := lt_trans (by norm_num) hden4
  have ht : 0 < t := div_pos (by linarith) hden
  have ht1 : t < 1 := by
    apply (div_lt_one hden).mpr
    dsimp [den]
    linarith
  let p : Plane := (-16 / den, 0)
  refine ⟨p, ?_, ?_⟩
  · refine ⟨1 - t, t, by linarith, ht.le, by ring, ?_⟩
    apply Prod.ext
    · dsimp [t, p, pentagonW, pentagonX, SupportDirection.rotate]
      field_simp [ne_of_gt hden]
      dsimp [den]
      nlinarith [d.unit]
    · dsimp [t, p, pentagonW, pentagonX, SupportDirection.rotate]
      field_simp [ne_of_gt hden]
      dsimp [den]
      ring
  · apply horizontal_mem_interior_kite
    · apply (lt_div_iff₀ hden).mpr
      dsimp [den] at hden4 ⊢
      linarith
    · exact div_neg_of_neg_of_pos (by norm_num) hden

/-- Every orientation-preserving placement of a region with the three
specified original pentagon edges overlaps the fixed light kite. -/
theorem kite_overlaps_rotated_pentagon_edges (B : Set Plane)
    (hB : closure (interior B) = B)
    (hX : segment ℝ (0 : Plane) pentagonX ⊆ B)
    (hZ : segment ℝ (0 : Plane) pentagonZ ⊆ B)
    (hWX : segment ℝ pentagonW pentagonX ⊆ B)
    (d : SupportDirection) :
    (interior kiteRegion ∩ interior (d.rotation '' B)).Nonempty := by
  by_contra hnone
  have hdis : Disjoint (interior kiteRegion) (interior (d.rotation '' B)) := by
    rw [Set.disjoint_left]
    exact fun p hp hp' => hnone ⟨p, hp, hp'⟩
  have hreg := regularClosed_image d.rotation hB
  have hxray : segment ℝ (0 : Plane) (d.rotate pentagonX) ⊆ d.rotation '' B := by
    simpa only [rotate_zero] using rotate_segment_subset d hX
  have hzray : segment ℝ (0 : Plane) (d.rotate pentagonZ) ⊆ d.rotation '' B := by
    simpa only [rotate_zero] using rotate_segment_subset d hZ
  obtain ⟨hx, hy, hxy⟩ := fitted_rotation_bounds d
    (ray_mem_missingCone_of_disjoint hreg hxray hdis)
    (ray_mem_missingCone_of_disjoint hreg hzray hdis)
  obtain ⟨p, hpedge, hpH⟩ := fitted_edge_crosses_kite d hx hy hxy
  exact hnone (interior_overlap_of_mem_regularClosed hreg hpH
    (rotate_segment_subset d hWX hpedge))

/-- Reflection in the symmetry axis of the fixed kite. -/
def kiteReflection : Plane ≃ₜ Plane where
  toFun p := (-p.1, p.2)
  invFun p := (-p.1, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem kiteReflection_image : kiteReflection '' kiteRegion = kiteRegion := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa [kiteReflection, kiteRegion, abs_neg] using hq
  · intro hp
    refine ⟨kiteReflection p, ?_, ?_⟩
    · simpa [kiteReflection, kiteRegion, abs_neg] using hp
    · simp [kiteReflection]

/-- Reflection of an overlapping placement still overlaps the symmetric
fixed face.  Together with the rotation theorem this treats both planar
orientation choices. -/
theorem kite_overlaps_reflected_pentagon_edges (B : Set Plane)
    (hB : closure (interior B) = B)
    (hX : segment ℝ (0 : Plane) pentagonX ⊆ B)
    (hZ : segment ℝ (0 : Plane) pentagonZ ⊆ B)
    (hWX : segment ℝ pentagonW pentagonX ⊆ B)
    (d : SupportDirection) :
    (interior kiteRegion ∩
      interior (kiteReflection '' (d.rotation '' B))).Nonempty := by
  obtain ⟨p, hpH, hpB⟩ := kite_overlaps_rotated_pentagon_edges B hB hX hZ hWX d
  refine ⟨kiteReflection p, ?_, ?_⟩
  · rw [← kiteReflection_image, ← kiteReflection.image_interior]
    exact ⟨p, hpH, rfl⟩
  · rw [← kiteReflection.image_interior]
    exact ⟨p, hpB, rfl⟩

end Ununfoldability.Vertex.SevenFace

end
