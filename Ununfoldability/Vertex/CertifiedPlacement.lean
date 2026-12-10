module

public import Ununfoldability.Vertex.TrailPlacement
public import Ununfoldability.Vertex.Noncrossing

@[expose] public section

noncomputable section

/-!
# From checked noninterlacing coverage to connected rigid placements

This module combines the finite checker with the actual planar construction.
The hypotheses explicitly provide the face regions, supporting functionals,
and negations of the remaining finite exclusion branches. The conclusion gives
rigid maps of every intact original face, original-label consecutive hinges,
disjoint interiors, and the checked local noninterlacing property. Connected
input regions give a connected placed union when there is at least one face.

No interpretation as cuts or vertex copies on an embedded surface is asserted.
In particular, this is a conditional construction, not the full minimum theorem.
-/

namespace Ununfoldability.Vertex

/-- The explicit support-strip construction also preserves connectedness for
a nonempty finite family of connected intact regions. -/
theorem exists_connected_finite_support_strip {n : ℕ}
    (faces : Fin n → WeakSupportFace) (hn : 0 < n)
    (hc : ∀ i, IsConnected (faces i).region) :
    ∃ place : Fin n → Plane → Plane,
      (∀ i p q, euclideanSq (place i p) (place i q) = euclideanSq p q) ∧
      (∀ i j, i.val + 1 = j.val →
        place i (faces i).exit = place j (faces j).entry) ∧
      (∀ i j, i ≠ j → Disjoint
        (interior (place i '' (faces i).region))
        (interior (place j '' (faces j).region))) ∧
      IsConnected (⋃ i, place i '' (faces i).region) := by
  cases n with
  | zero => omega
  | succ n =>
    let extended : ℕ → WeakSupportFace := fun k =>
      if h : k < n + 1 then faces ⟨k, h⟩ else faces 0
    have hext (i : Fin (n + 1)) : extended i.val = faces i := by
      simp only [extended, dite_eq_left i.isLt]
    have hregion (i : Fin (n + 1)) : stripRegion extended i.val =
        stripPlacement extended i.val '' (faces i).region := by
      change stripPlacement extended i.val '' (extended i.val).region = _
      rw [hext i]
    refine ⟨fun i => stripPlacement extended i.val, ?_, ?_, ?_, ?_⟩
    · intro i p q
      exact stripPlacement_rigid extended i.val p q
    · intro i j hij
      rw [← hext i, ← hext j]
      simpa only [hij] using stripPlacement_hinge extended i.val
    · intro i j hij
      have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simpa only [hregion i, hregion j] using stripRegion_interiors_disjoint extended hval
    · have hconnected : IsConnected (⋃ k < n + 1, stripRegion extended k) := by
        apply stripRegion_prefix_connected extended n
        intro k hk
        have hk' : k < n + 1 := by omega
        simpa only [hext ⟨k, hk'⟩] using hc ⟨k, hk'⟩
      have hunion : (⋃ i : Fin (n + 1), stripPlacement extended i.val '' (faces i).region) =
          ⋃ k < n + 1, stripRegion extended k := by
        ext p
        simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨i, hi⟩
          exact ⟨i.val, i.isLt, by simpa only [hregion i] using hi⟩
        · rintro ⟨k, hk, hp⟩
          exact ⟨⟨k, hk⟩, by simpa only [hregion ⟨k, hk⟩] using hp⟩
      exact hunion.symm ▸ hconnected

namespace Minima

/-- Concrete geometric properties of the maps applied to intact original
faces. The trail-to-face equivalence proves that every original face is used
exactly once; these maps are indexed in that verified order. -/
def IsRigidTrailPlacement {g : Incidence} {table : List (List Model)}
    {a : Assignment} {t : Trail} (ht : IsSupportTrail g table a t)
    (geom : FaceGeometry g) (place : Fin t.length → Plane → Plane) : Prop :=
  (∀ i p q, euclideanSq (place i p) (place i q) = euclideanSq p q) ∧
  (∀ i j, i.val + 1 = j.val →
    (t.get i).exit = (t.get j).entry ∧
    place i (geom.vertex (trailFace ht i) (t.get i).exit) =
      place j (geom.vertex (trailFace ht j) (t.get j).entry)) ∧
  (∀ i j, i ≠ j → Disjoint
    (interior (place i '' geom.region (trailFace ht i)))
    (interior (place j '' geom.region (trailFace ht j))))

theorem supportTrail_connected_rigid_placement
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (geom : FaceGeometry g)
    (hm : ModelsGeometricallySupported geom table a)
    (hn : 0 < g.faces.length) (hc : ∀ f, IsConnected (geom.region f)) :
    ∃ place : Fin t.length → Plane → Plane,
      IsRigidTrailPlacement ht geom place ∧
      IsConnected (⋃ i, place i '' geom.region (trailFace ht i)) := by
  obtain ⟨place, hr, hh, hd, hconnected⟩ :=
    exists_connected_finite_support_strip (trailSupportFace ht geom hm)
      (by simpa only [ht.1] using hn)
      (fun i => by simpa only [trailSupportFace_region] using hc (trailFace ht i))
  refine ⟨place, ⟨hr, ?_, ?_⟩, ?_⟩
  · intro i j hij
    exact ⟨consecutive_get ht.2.2.2 i j hij, by simpa using hh i j hij⟩
  · intro i j hij
    simpa only [trailSupportFace_region] using hd i j hij
  · simpa only [trailSupportFace_region] using hconnected

/-- Resolve the explicitly excluded branches of finite noninterlacing
coverage and construct actual rigid planar placements of the resulting trail.
Every geometric support hypothesis appears in the statement. -/
theorem rigid_placement_of_noncrossing_covered
    {g : Incidence} {rotations : VertexRotations} {residuals : List Assignment}
    {a : Assignment} (hcover : NoncrossingCovered g rotations residuals a)
    (geom : FaceGeometry g) (hm : ModelsGeometricallySupported geom (modelTable g) a)
    (hhull : ¬HullExcluded g (modelTable g) a)
    (hcorner : ¬CubicCornerExcluded g (modelTable g) a) (hresidual : a ∉ residuals) :
    ∃ (t : Trail) (ht : IsSupportTrail g (modelTable g) a t)
      (place : Fin t.length → Plane → Plane),
      IsRotationSystem g rotations ∧ NoninterlacingTrail rotations t ∧
      IsRigidTrailPlacement ht geom place := by
  rcases hcover with htrail | hh | hc | hr
  · obtain ⟨t, ht, hrot, hnc⟩ := htrail
    obtain ⟨place, hp⟩ := supportTrail_rigid_placement ht geom hm
    exact ⟨t, ht, place, hrot, hnc, hp⟩
  · exact False.elim (hhull hh)
  · exact False.elim (hcorner hc)
  · exact False.elim (hresidual hr)

/-- For connected input regions, the checked noninterlacing trail produces a
connected planar union in addition to rigidity and disjoint actual interiors.
The positive face count is necessary because the empty union is not connected. -/
theorem rigid_connected_placement_of_noncrossing_covered
    {g : Incidence} {rotations : VertexRotations} {residuals : List Assignment}
    {a : Assignment} (hcover : NoncrossingCovered g rotations residuals a)
    (geom : FaceGeometry g) (hm : ModelsGeometricallySupported geom (modelTable g) a)
    (hn : 0 < g.faces.length) (hc : ∀ f, IsConnected (geom.region f))
    (hhull : ¬HullExcluded g (modelTable g) a)
    (hcorner : ¬CubicCornerExcluded g (modelTable g) a) (hresidual : a ∉ residuals) :
    ∃ (t : Trail) (ht : IsSupportTrail g (modelTable g) a t)
      (place : Fin t.length → Plane → Plane),
      IsRotationSystem g rotations ∧ NoninterlacingTrail rotations t ∧
      IsRigidTrailPlacement ht geom place ∧
      IsConnected (⋃ i, place i '' geom.region (trailFace ht i)) := by
  rcases hcover with htrail | hh | hcorner' | hr
  · obtain ⟨t, ht, hrot, hnc⟩ := htrail
    obtain ⟨place, hp, hconnected⟩ := supportTrail_connected_rigid_placement ht geom hm hn hc
    exact ⟨t, ht, place, hrot, hnc, hp, hconnected⟩
  · exact False.elim (hhull hh)
  · exact False.elim (hcorner hcorner')
  · exact False.elim (hresidual hr)

/-- Direct end-to-end conditional construction from the two actual finite
checker equalities. The remaining hull, corner, and residual branches are
explicitly ruled out, rather than assumed sound through a record field. -/
theorem checked_entry_connected_rigid_placement
    (e : Entry) (rotations : VertexRotations)
    (hcheck : checkTreeEntry e = true)
    (hnc : checkNoncrossingWitnesses e.incidence rotations e.trails = true)
    (a : Assignment) (ha : a ∈ assignments e.incidence)
    (geom : FaceGeometry e.incidence)
    (hm : ModelsGeometricallySupported geom (modelTable e.incidence) a)
    (hn : 0 < e.incidence.faces.length) (hc : ∀ f, IsConnected (geom.region f))
    (hhull : ¬HullExcluded e.incidence (modelTable e.incidence) a)
    (hcorner : ¬CubicCornerExcluded e.incidence (modelTable e.incidence) a)
    (hresidual : a ∉ e.residuals) :
    ∃ (t : Trail) (ht : IsSupportTrail e.incidence (modelTable e.incidence) a t)
      (place : Fin t.length → Plane → Plane),
      IsRotationSystem e.incidence rotations ∧ NoninterlacingTrail rotations t ∧
      IsRigidTrailPlacement ht geom place ∧
      IsConnected (⋃ i, place i '' geom.region (trailFace ht i)) :=
  rigid_connected_placement_of_noncrossing_covered
    (checkTreeEntry_noncrossing_sound e rotations hcheck hnc a ha)
    geom hm hn hc hhull hcorner hresidual

end Minima
end Ununfoldability.Vertex

end
