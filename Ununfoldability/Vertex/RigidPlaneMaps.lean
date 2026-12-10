module

public import Ununfoldability.Vertex.SevenFacePentagon
public import Mathlib.Topology.Algebra.Group.ContinuousDiv

@[expose] public section

noncomputable section

/-!
# Classification of all rigid maps of the actual plane

A map preserving the squared Euclidean distance is classified from the
images of the two coordinate basis vectors. No continuity, linearity,
surjectivity, angle parametrization, or preselected orientation is assumed.
If the origin is fixed, the map is a support-direction rotation or that
rotation followed by reflection in the kite's symmetry axis. Removing the
origin condition adds exactly a translation.

This upgrades the seven-face local obstruction from parametrized rotations
and reflections to arbitrary rigid placements of the intact pentagon at
the common hinge. All proofs here are uncompiled drafts.
-/

namespace Ununfoldability.Vertex

open Set

def planeInner (p q : Plane) : ℝ := p.1 * q.1 + p.2 * q.2

theorem normSq_eq_of_rigid_zero (f : Plane → Plane) (hzero : f 0 = 0)
    (hrigid : ∀ p q, euclideanSq (f p) (f q) = euclideanSq p q) (p : Plane) :
    (f p).1 ^ 2 + (f p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  simpa [euclideanSq, hzero] using hrigid 0 p

theorem planeInner_eq_of_rigid_zero (f : Plane → Plane) (hzero : f 0 = 0)
    (hrigid : ∀ p q, euclideanSq (f p) (f q) = euclideanSq p q) (p q : Plane) :
    planeInner (f p) (f q) = planeInner p q := by
  have hp := normSq_eq_of_rigid_zero f hzero hrigid p
  have hq := normSq_eq_of_rigid_zero f hzero hrigid q
  have hd := hrigid p q
  dsimp [euclideanSq] at hd
  dsimp [planeInner]
  nlinarith

/-- Every origin-fixing Euclidean rigid map is exactly a rotation or a
reflection after a rotation. In particular, no other discontinuous or
nonlinear distance-preserving maps are omitted from the obstruction. -/
theorem rigidPlaneMap_zero_classification
    (f : Plane → Plane) (hzero : f 0 = 0)
    (hrigid : ∀ p q, euclideanSq (f p) (f q) = euclideanSq p q) :
    ∃ d : SupportDirection,
      f = d.rotate ∨ f = (fun p => SevenFace.kiteReflection (d.rotate p)) := by
  let u : Plane := f (1, 0)
  let v : Plane := f (0, 1)
  have hu : u.1 ^ 2 + u.2 ^ 2 = 1 := by
    simpa [u] using normSq_eq_of_rigid_zero f hzero hrigid (1, 0)
  have hv : v.1 ^ 2 + v.2 ^ 2 = 1 := by
    simpa [v] using normSq_eq_of_rigid_zero f hzero hrigid (0, 1)
  have huv : u.1 * v.1 + u.2 * v.2 = 0 := by
    simpa [u, v, planeInner] using
      planeInner_eq_of_rigid_zero f hzero hrigid (1, 0) (0, 1)
  have hpu (p : Plane) : (f p).1 * u.1 + (f p).2 * u.2 = p.1 := by
    simpa [u, planeInner] using planeInner_eq_of_rigid_zero f hzero hrigid p (1, 0)
  have hpv (p : Plane) : (f p).1 * v.1 + (f p).2 * v.2 = p.2 := by
    simpa [v, planeInner] using planeInner_eq_of_rigid_zero f hzero hrigid p (0, 1)
  let delta : ℝ := u.1 * v.2 - u.2 * v.1
  have hdeltaSq : delta ^ 2 = 1 := by
    calc
      delta ^ 2 = (u.1 ^ 2 + u.2 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) -
          (u.1 * v.1 + u.2 * v.2) ^ 2 := by dsimp [delta]; ring
      _ = 1 := by rw [hu, hv, huv]; norm_num
  have hv₁ : v.1 = -(delta * u.2) := by
    dsimp [delta]
    linear_combination (-v.1) * hu + u.1 * huv
  have hv₂ : v.2 = delta * u.1 := by
    dsimp [delta]
    linear_combination (-v.2) * hu + u.2 * huv
  have hdelta : delta = 1 ∨ delta = -1 := by
    have hfactor : (delta - 1) * (delta + 1) = 0 := by nlinarith [hdeltaSq]
    rcases mul_eq_zero.mp hfactor with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hdelta with hdelta | hdelta
  · have hv₁' : v.1 = -u.2 := by simpa only [hdelta, one_mul] using hv₁
    have hv₂' : v.2 = u.1 := by simpa only [hdelta, one_mul] using hv₂
    let d : SupportDirection := ⟨u.1, -u.2, by nlinarith [hu]⟩
    refine ⟨d, Or.inl ?_⟩
    funext p
    have hpx := hpu p
    have hpy := hpv p
    rw [hv₁', hv₂'] at hpy
    apply Prod.ext
    · change (f p).1 = u.1 * p.1 + (-u.2) * p.2
      linear_combination u.1 * hpx - u.2 * hpy - (f p).1 * hu
    · change (f p).2 = -(-u.2) * p.1 + u.1 * p.2
      linear_combination u.2 * hpx + u.1 * hpy - (f p).2 * hu
  · have hv₁' : v.1 = u.2 := by
      simpa only [hdelta, neg_one_mul, neg_neg] using hv₁
    have hv₂' : v.2 = -u.1 := by simpa only [hdelta, neg_one_mul] using hv₂
    let d : SupportDirection := ⟨-u.1, -u.2, by nlinarith [hu]⟩
    refine ⟨d, Or.inr ?_⟩
    funext p
    have hpx := hpu p
    have hpy := hpv p
    rw [hv₁', hv₂'] at hpy
    apply Prod.ext
    · change (f p).1 = -((-u.1) * p.1 + (-u.2) * p.2)
      linear_combination u.1 * hpx + u.2 * hpy - (f p).1 * hu
    · change (f p).2 = -(-u.2) * p.1 + (-u.1) * p.2
      linear_combination u.2 * hpx - u.1 * hpy - (f p).2 * hu

/-- The classification also constructs an actual plane homeomorphism
equal to the given rigid map; continuity and surjectivity are conclusions. -/
theorem rigidPlaneMap_zero_homeomorph
    (f : Plane → Plane) (hzero : f 0 = 0)
    (hrigid : ∀ p q, euclideanSq (f p) (f q) = euclideanSq p q) :
    ∃ e : Plane ≃ₜ Plane, ∀ p, e p = f p := by
  obtain ⟨d, h | h⟩ := rigidPlaneMap_zero_classification f hzero hrigid
  · refine ⟨d.rotation, ?_⟩
    intro p
    exact (congrFun h p).symm
  · refine ⟨d.rotation.trans SevenFace.kiteReflection, ?_⟩
    intro p
    exact (congrFun h p).symm

/-- An arbitrary Euclidean rigid map, without a fixed-origin condition,
is likewise a homeomorphism. Its translation is exactly the image of zero. -/
theorem rigidPlaneMap_homeomorph
    (f : Plane → Plane)
    (hrigid : ∀ p q, euclideanSq (f p) (f q) = euclideanSq p q) :
    ∃ e : Plane ≃ₜ Plane, ∀ p, e p = f p := by
  let g : Plane → Plane := fun p => f p - f 0
  have hgzero : g 0 = 0 := by simp [g]
  have hgrigid : ∀ p q, euclideanSq (g p) (g q) = euclideanSq p q := by
    intro p q
    exact (euclideanSq_sub_same (f p) (f q) (f 0)).trans (hrigid p q)
  obtain ⟨e, he⟩ := rigidPlaneMap_zero_homeomorph g hgzero hgrigid
  refine ⟨e.trans (Homeomorph.addRight (f 0)), ?_⟩
  intro p
  change e p + f 0 = f p
  rw [he p]
  exact sub_add_cancel (f p) (f 0)

theorem continuous_of_euclideanRigid
    (f : Plane → Plane)
    (hrigid : ∀ p q, euclideanSq (f p) (f q) = euclideanSq p q) : Continuous f := by
  obtain ⟨e, he⟩ := rigidPlaneMap_homeomorph f hrigid
  have hf : f = (e : Plane → Plane) := funext fun p => (he p).symm
  rw [hf]
  exact e.continuous

/-- Fixing the origin makes a rigid map preserve every linear combination.
This is a consequence of the classification, not an assumed linearity law. -/
theorem euclideanSq_preserving_zero_combo
    (f : Plane → Plane) (hzero : f 0 = 0)
    (hrigid : ∀ p q, euclideanSq (f p) (f q) = euclideanSq p q)
    (a b : ℝ) (p q : Plane) :
    f (a • p + b • q) = a • f p + b • f q := by
  obtain ⟨d, h | h⟩ := rigidPlaneMap_zero_classification f hzero hrigid
  · rw [h]
    exact SevenFace.rotate_combo d a b p q
  · rw [h]
    apply Prod.ext <;>
      dsimp [SevenFace.kiteReflection, SupportDirection.rotate] <;> ring

/-- Every squared-distance-preserving plane map preserves affine
combinations, including maps whose hinge is translated away from zero. -/
theorem euclideanSq_preserving_combo
    (f : Plane → Plane)
    (hrigid : ∀ p q, euclideanSq (f p) (f q) = euclideanSq p q)
    (a b : ℝ) (hab : a + b = 1) (p q : Plane) :
    f (a • p + b • q) = a • f p + b • f q := by
  let g : Plane → Plane := fun p => f p - f 0
  have hgzero : g 0 = 0 := by simp [g]
  have hgrigid : ∀ p q, euclideanSq (g p) (g q) = euclideanSq p q := by
    intro p q
    exact (euclideanSq_sub_same (f p) (f q) (f 0)).trans (hrigid p q)
  have hcombo := euclideanSq_preserving_zero_combo g hgzero hgrigid a b p q
  have hfst := congrArg Prod.fst hcombo
  have hsnd := congrArg Prod.snd hcombo
  dsimp [g] at hfst hsnd
  apply Prod.ext
  · change (f (a • p + b • q)).1 = a * (f p).1 + b * (f q).1
    linear_combination hfst - (f 0).1 * hab
  · change (f (a • p + b • q)).2 = a * (f p).2 + b * (f q).2
    linear_combination hsnd - (f 0).2 * hab

/-- The image of an original straight edge is exactly the straight edge
between its images under any Euclidean rigid placement. -/
theorem euclideanSq_preserving_image_segment
    (f : Plane → Plane)
    (hrigid : ∀ p q, euclideanSq (f p) (f q) = euclideanSq p q)
    (p q : Plane) :
    f '' segment ℝ p q = segment ℝ (f p) (f q) := by
  ext z
  constructor
  · rintro ⟨_, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
    exact ⟨a, b, ha, hb, hab,
      (euclideanSq_preserving_combo f hrigid a b hab p q).symm⟩
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    exact ⟨a • p + b • q, ⟨a, b, ha, hb, hab, rfl⟩,
      euclideanSq_preserving_combo f hrigid a b hab p q⟩

theorem euclideanSq_preserving_segment_subset
    (f : Plane → Plane)
    (hrigid : ∀ p q, euclideanSq (f p) (f q) = euclideanSq p q)
    {B : Set Plane} {p q : Plane} (h : segment ℝ p q ⊆ B) :
    segment ℝ (f p) (f q) ⊆ f '' B := by
  rw [← euclideanSq_preserving_image_segment f hrigid p q]
  exact Set.image_mono h

/-- Polarization of three preserved distances gives the dot product of
two incident vectors, with an arbitrary common base point. -/
theorem euclideanSq_preserving_sub_inner
    (f : Plane → Plane)
    (hrigid : ∀ p q, euclideanSq (f p) (f q) = euclideanSq p q)
    (base p q : Plane) :
    planeInner (f p - f base) (f q - f base) =
      planeInner (p - base) (q - base) := by
  have hp := hrigid base p
  have hq := hrigid base q
  have hpq := hrigid p q
  dsimp [euclideanSq] at hp hq hpq
  dsimp [planeInner]
  nlinarith

/-- Inverting a homeomorphic rigid map preserves the same squared
Euclidean distance; this does not use the product metric on `Plane`. -/
theorem euclideanSq_preserving_homeomorph_symm
    (e : Plane ≃ₜ Plane)
    (hrigid : ∀ p q, euclideanSq (e p) (e q) = euclideanSq p q)
    (p q : Plane) :
    euclideanSq (e.symm p) (e.symm q) = euclideanSq p q := by
  simpa using (hrigid (e.symm p) (e.symm q)).symm

theorem euclideanSq_preserving_image_regularClosed
    (f : Plane → Plane)
    (hrigid : ∀ p q, euclideanSq (f p) (f q) = euclideanSq p q)
    {B : Set Plane} (hB : closure (interior B) = B) :
    closure (interior (f '' B)) = f '' B := by
  obtain ⟨e, he⟩ := rigidPlaneMap_homeomorph f hrigid
  have hf : f = (e : Plane → Plane) := funext fun p => (he p).symm
  rw [hf, ← e.image_interior, ← e.image_closure, hB]

namespace SevenFace

/-- The local kite obstruction covers *every* rigid map fixing the shared
hinge, with neither continuity nor an orientation assumption supplied. -/
theorem kite_overlaps_rigid_pentagon_edges (B : Set Plane)
    (hB : closure (interior B) = B)
    (hX : segment ℝ (0 : Plane) pentagonX ⊆ B)
    (hZ : segment ℝ (0 : Plane) pentagonZ ⊆ B)
    (hWX : segment ℝ pentagonW pentagonX ⊆ B)
    (f : Plane → Plane) (hzero : f 0 = 0)
    (hrigid : ∀ p q, euclideanSq (f p) (f q) = euclideanSq p q) :
    (interior kiteRegion ∩ interior (f '' B)).Nonempty := by
  obtain ⟨d, h | h⟩ := rigidPlaneMap_zero_classification f hzero hrigid
  · rw [h]
    exact kite_overlaps_rotated_pentagon_edges B hB hX hZ hWX d
  · rw [h]
    have hoverlap := kite_overlaps_reflected_pentagon_edges B hB hX hZ hWX d
    change (interior kiteRegion ∩ interior (kiteReflection '' (d.rotate '' B))).Nonempty at hoverlap
    simpa only [Set.image_image, Function.comp_def] using hoverlap

/-- Unconditional overlap for the actual intact pentagon under an arbitrary
rigid map fixing its original `Y` hinge. -/
theorem kite_overlaps_rigid_pentagon
    (f : Plane → Plane) (hzero : f 0 = 0)
    (hrigid : ∀ p q, euclideanSq (f p) (f q) = euclideanSq p q) :
    (interior kiteRegion ∩ interior (f '' pentagonRegion)).Nonempty :=
  kite_overlaps_rigid_pentagon_edges pentagonRegion pentagonRegion_regularClosed
    pentagon_zero_X_edge pentagon_zero_Z_edge pentagon_W_X_edge f hzero hrigid

end SevenFace
end Ununfoldability.Vertex

end
