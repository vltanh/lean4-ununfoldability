module

public import Ununfoldability.Vertex.RigidPlaneMaps
public import Ununfoldability.Vertex.SevenFaceCorner
public import Ununfoldability.Vertex.SevenFaceKite

@[expose] public section

noncomputable section

/-!
# Both seven-face hinges obstruct arbitrary rigid placements

The regions in these statements are the actual intact kite and pentagon.
The hypotheses on their placements are only squared-distance preservation
and agreement at the relevant original vertex. Continuity, affine edge
images, regular closure of the image, and a relative orientation are all
derived. The last three theorems allow both faces to move independently.

All proofs are uncompiled drafts.
-/

namespace Ununfoldability.Vertex.SevenFace

open Set

/-- The actual two original edges incident to the left kite corner retain
the incompatible norm and dot-product data under every rigid placement. -/
theorem pentagon_overlaps_rigid_kite_at_X_left
    (f : Plane → Plane) (hhinge : f kiteL = pentagonX)
    (hrigid : ∀ p q, euclideanSq (f p) (f q) = euclideanSq p q) :
    (interior pentagonRegion ∩ interior (f '' kiteRegion)).Nonempty := by
  let p : Plane := f kiteA - pentagonX
  let q : Plane := f 0 - pentagonX
  have hpEnd : pentagonX + p = f kiteA := by
    apply Prod.ext <;> dsimp [p] <;> ring
  have hqEnd : pentagonX + q = f 0 := by
    apply Prod.ext <;> dsimp [q] <;> ring
  have hpseg : segment ℝ pentagonX (pentagonX + p) ⊆ f '' kiteRegion := by
    rw [hpEnd]
    simpa only [hhinge] using
      euclideanSq_preserving_segment_subset f hrigid kite_L_A_edge
  have hqseg : segment ℝ pentagonX (pentagonX + q) ⊆ f '' kiteRegion := by
    rw [hqEnd]
    simpa only [hhinge] using
      euclideanSq_preserving_segment_subset f hrigid kite_L_zero_edge
  have hp : planeNormSq p = 1100 := by
    calc
      planeNormSq p = euclideanSq pentagonX (f kiteA) := rfl
      _ = euclideanSq kiteL kiteA := by simpa only [hhinge] using hrigid kiteL kiteA
      _ = 1100 := by
        dsimp [euclideanSq, kiteL, kiteA]
        nlinarith [kiteHeight_sq]
  have hq : planeNormSq q = 68 := by
    calc
      planeNormSq q = euclideanSq pentagonX (f 0) := rfl
      _ = euclideanSq kiteL 0 := by simpa only [hhinge] using hrigid kiteL 0
      _ = 68 := by
        dsimp [euclideanSq, kiteL]
        nlinarith [kiteHeight_sq]
  have hpq : planeDot p q = 240 := by
    have h := euclideanSq_preserving_sub_inner f hrigid kiteL kiteA 0
    rw [hhinge] at h
    calc
      planeDot p q = planeInner (f kiteA - pentagonX) (f 0 - pentagonX) := rfl
      _ = planeInner (kiteA - kiteL) ((0 : Plane) - kiteL) := h
      _ = 240 := by
        dsimp [planeInner, kiteA, kiteL]
        nlinarith [kiteHeight_sq]
  exact pentagon_overlaps_kite_incident_edges (f '' kiteRegion)
    (euclideanSq_preserving_image_regularClosed f hrigid kiteRegion_regularClosed)
    p q hpseg hqseg hp hq hpq

/-- Reflection in the kite symmetry axis exchanges its two original
convex corners while preserving the entire region. -/
theorem pentagon_overlaps_rigid_kite_at_X_right
    (f : Plane → Plane) (hhinge : f kiteR = pentagonX)
    (hrigid : ∀ p q, euclideanSq (f p) (f q) = euclideanSq p q) :
    (interior pentagonRegion ∩ interior (f '' kiteRegion)).Nonempty := by
  let g : Plane → Plane := fun p => f (kiteReflection p)
  have href : kiteReflection kiteL = kiteR := by
    apply Prod.ext <;> dsimp [kiteReflection, kiteL, kiteR] <;> ring
  have hghinge : g kiteL = pentagonX := by
    change f (kiteReflection kiteL) = pentagonX
    rw [href]
    exact hhinge
  have hgrigid : ∀ p q, euclideanSq (g p) (g q) = euclideanSq p q := by
    intro p q
    calc
      euclideanSq (g p) (g q) = euclideanSq (kiteReflection p) (kiteReflection q) :=
        hrigid _ _
      _ = euclideanSq p q := by
        dsimp [euclideanSq, kiteReflection]
        ring
  have himage : g '' kiteRegion = f '' kiteRegion := by
    calc
      g '' kiteRegion = f '' (kiteReflection '' kiteRegion) :=
        (Set.image_image f kiteReflection kiteRegion).symm
      _ = f '' kiteRegion := by rw [kiteReflection_image]
  rw [← himage]
  exact pentagon_overlaps_rigid_kite_at_X_left g hghinge hgrigid

/-- Transport a proved fixed-frame hinge obstruction to two arbitrary
rigid placements. The inverse normalization is constructed from rigidity. -/
theorem overlap_of_rigid_placements
    (A B : Set Plane) (a b : Plane)
    (hfixed : ∀ (h : Plane → Plane), h b = a →
      (∀ p q, euclideanSq (h p) (h q) = euclideanSq p q) →
      (interior A ∩ interior (h '' B)).Nonempty)
    (f g : Plane → Plane)
    (hf : ∀ p q, euclideanSq (f p) (f q) = euclideanSq p q)
    (hg : ∀ p q, euclideanSq (g p) (g q) = euclideanSq p q)
    (hhinge : f a = g b) :
    (interior (f '' A) ∩ interior (g '' B)).Nonempty := by
  obtain ⟨e, he⟩ := rigidPlaneMap_homeomorph f hf
  have hfFun : f = (e : Plane → Plane) := funext fun p => (he p).symm
  have heRigid : ∀ p q, euclideanSq (e p) (e q) = euclideanSq p q := by
    intro p q
    rw [he p, he q]
    exact hf p q
  let h : Plane → Plane := fun p => e.symm (g p)
  have hhRigid : ∀ p q, euclideanSq (h p) (h q) = euclideanSq p q := by
    intro p q
    exact (euclideanSq_preserving_homeomorph_symm e heRigid (g p) (g q)).trans (hg p q)
  have hhhinge : h b = a := by
    change e.symm (g b) = a
    rw [← hhinge, ← he a]
    exact e.symm_apply_apply a
  have himage : e '' (h '' B) = g '' B := by
    rw [Set.image_image]
    exact Set.image_congr' fun p => e.apply_symm_apply (g p)
  obtain ⟨z, hzA, hzB⟩ := hfixed h hhhinge hhRigid
  refine ⟨e z, ?_, ?_⟩
  · rw [hfFun, ← e.image_interior]
    exact ⟨z, hzA, rfl⟩
  · rw [← himage, ← e.image_interior]
    exact ⟨z, hzB, rfl⟩

/-- The original `Y` hinge forces overlap regardless of both faces'
translations, rotations, or reflected orientations. -/
theorem rigid_placements_overlap_at_Y
    (kitePlace pentagonPlace : Plane → Plane)
    (hkite : ∀ p q, euclideanSq (kitePlace p) (kitePlace q) = euclideanSq p q)
    (hpentagon : ∀ p q,
      euclideanSq (pentagonPlace p) (pentagonPlace q) = euclideanSq p q)
    (hhinge : kitePlace 0 = pentagonPlace 0) :
    (interior (kitePlace '' kiteRegion) ∩
      interior (pentagonPlace '' pentagonRegion)).Nonempty :=
  overlap_of_rigid_placements kiteRegion pentagonRegion 0 0
    kite_overlaps_rigid_pentagon kitePlace pentagonPlace hkite hpentagon hhinge

/-- The left original `X` hinge likewise forces overlap for two arbitrary
rigidly placed intact faces. -/
theorem rigid_placements_overlap_at_X_left
    (kitePlace pentagonPlace : Plane → Plane)
    (hkite : ∀ p q, euclideanSq (kitePlace p) (kitePlace q) = euclideanSq p q)
    (hpentagon : ∀ p q,
      euclideanSq (pentagonPlace p) (pentagonPlace q) = euclideanSq p q)
    (hhinge : kitePlace kiteL = pentagonPlace pentagonX) :
    (interior (kitePlace '' kiteRegion) ∩
      interior (pentagonPlace '' pentagonRegion)).Nonempty := by
  simpa only [Set.inter_comm] using
    overlap_of_rigid_placements pentagonRegion kiteRegion pentagonX kiteL
      pentagon_overlaps_rigid_kite_at_X_left pentagonPlace kitePlace
      hpentagon hkite hhinge.symm

/-- The symmetric right original `X` hinge has the same universal
obstruction. These two cases cover either convex corner of a kite. -/
theorem rigid_placements_overlap_at_X_right
    (kitePlace pentagonPlace : Plane → Plane)
    (hkite : ∀ p q, euclideanSq (kitePlace p) (kitePlace q) = euclideanSq p q)
    (hpentagon : ∀ p q,
      euclideanSq (pentagonPlace p) (pentagonPlace q) = euclideanSq p q)
    (hhinge : kitePlace kiteR = pentagonPlace pentagonX) :
    (interior (kitePlace '' kiteRegion) ∩
      interior (pentagonPlace '' pentagonRegion)).Nonempty := by
  simpa only [Set.inter_comm] using
    overlap_of_rigid_placements pentagonRegion kiteRegion pentagonX kiteR
      pentagon_overlaps_rigid_kite_at_X_right pentagonPlace kitePlace
      hpentagon hkite hhinge.symm

/-- The actual pentagon symmetry exchanges its two original `Y` vertices.
Its axis is `x = -2`, rather than the axis of the kite. -/
def pentagonReflection : Plane ≃ₜ Plane where
  toFun p := (-4 - p.1, p.2)
  invFun p := (-4 - p.1, p.2)
  left_inv p := by apply Prod.ext <;> dsimp <;> ring
  right_inv p := by apply Prod.ext <;> dsimp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem pentagonReflection_mem {p : Plane} (hp : p ∈ pentagonRegion) :
    pentagonReflection p ∈ pentagonRegion := by
  have h := (mem_pentagonRegion_iff p).mp hp
  apply (mem_pentagonRegion_iff _).mpr
  change -9 ≤ p.2 ∧ (-4 - p.1) + p.2 ≤ 0 ∧ p.2 - (-4 - p.1) ≤ 4 ∧
    (p.2 ≤ 4 * (-4 - p.1) ∨ 4 * (-4 - p.1) + p.2 ≤ -16)
  refine ⟨h.1, by linarith [h.2.2.1], by linarith [h.2.1], ?_⟩
  rcases h.2.2.2 with hn | hn
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

theorem pentagonReflection_image : pentagonReflection '' pentagonRegion = pentagonRegion := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact pentagonReflection_mem hq
  · intro hp
    refine ⟨pentagonReflection p, pentagonReflection_mem hp, ?_⟩
    apply Prod.ext <;> dsimp [pentagonReflection] <;> ring

theorem pentagonReflection_zero : pentagonReflection (0 : Plane) = pentagonW := by
  apply Prod.ext <;> dsimp [pentagonReflection, pentagonW] <;> ring

/-- The second original `Y` vertex of a pentagon is covered by its proved
symmetry. Together the four hinge theorems cover every mixed incidence. -/
theorem rigid_placements_overlap_at_Y_other
    (kitePlace pentagonPlace : Plane → Plane)
    (hkite : ∀ p q, euclideanSq (kitePlace p) (kitePlace q) = euclideanSq p q)
    (hpentagon : ∀ p q,
      euclideanSq (pentagonPlace p) (pentagonPlace q) = euclideanSq p q)
    (hhinge : kitePlace 0 = pentagonPlace pentagonW) :
    (interior (kitePlace '' kiteRegion) ∩
      interior (pentagonPlace '' pentagonRegion)).Nonempty := by
  let g : Plane → Plane := fun p => pentagonPlace (pentagonReflection p)
  have hg : ∀ p q, euclideanSq (g p) (g q) = euclideanSq p q := by
    intro p q
    calc
      euclideanSq (g p) (g q) =
          euclideanSq (pentagonReflection p) (pentagonReflection q) := hpentagon _ _
      _ = euclideanSq p q := by dsimp [euclideanSq, pentagonReflection]; ring
  have hghinge : kitePlace 0 = g 0 := by
    simpa only [g, pentagonReflection_zero] using hhinge
  have himage : g '' pentagonRegion = pentagonPlace '' pentagonRegion := by
    calc
      g '' pentagonRegion = pentagonPlace '' (pentagonReflection '' pentagonRegion) :=
        (Set.image_image pentagonPlace pentagonReflection pentagonRegion).symm
      _ = pentagonPlace '' pentagonRegion := by rw [pentagonReflection_image]
  simpa only [himage] using rigid_placements_overlap_at_Y kitePlace g hkite hg hghinge

end Ununfoldability.Vertex.SevenFace

end
