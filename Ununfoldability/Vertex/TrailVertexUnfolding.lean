module

public import Ununfoldability.Vertex.VertexUnfolding
public import Ununfoldability.Vertex.WholeFaceGluing

@[expose] public section

noncomputable section

/-!
# A support trail witnesses the general vertex-unfolding predicate

The general definition allows arbitrary original corner partitions and
retained original edges.  Here the already constructed matching of trail
corners supplies one particular cut, with every original edge cut.  A
continuous surjection from the connected whole-face trail quotient proves
connectivity of this cut.  The rigid strip maps provide its actual planar
placements.  No additional geometric or cutting premise is introduced.
Uncompiled draft.
-/

namespace Ununfoldability.Vertex.Minima

open Set Topology

variable {S : PolyhedralSurface} {table : List (List Model)}
  {a : Assignment} {t : Trail}

theorem trailFace_inverse (ht : IsSupportTrail S.incidence table a t)
    (f : Fin S.incidence.faces.length) :
    trailFace ht ((trailFaceEquiv ht).symm f) = f :=
  (trailFaceEquiv ht).apply_symm_apply f

def cornerToTrail (ht : IsSupportTrail S.incidence table a t) (c : S.Corner) :
    TrailCorner S.incidence t where
  position := (trailFaceEquiv ht).symm c.face
  vertex := c.vertex
  on_face := by
    change c.vertex ∈ S.incidence.faces.getD
      (trailFace ht ((trailFaceEquiv ht).symm c.face)).val []
    rw [trailFace_inverse ht]
    exact c.on_face

def cornerOfTrail (ht : IsSupportTrail S.incidence table a t)
    (c : TrailCorner S.incidence t) : S.Corner :=
  ⟨trailFace ht c.position, c.vertex, c.on_face⟩

@[simp] theorem cornerOfTrail_toTrail (ht : IsSupportTrail S.incidence table a t)
    (c : S.Corner) : cornerOfTrail ht (cornerToTrail ht c) = c := by
  apply PolyhedralSurface.Corner.ext
  · exact trailFace_inverse ht c.face
  · rfl

@[simp] theorem cornerToTrail_ofTrail (ht : IsSupportTrail S.incidence table a t)
    (c : TrailCorner S.incidence t) : cornerToTrail ht (cornerOfTrail ht c) = c := by
  apply TrailCorner.ext
  · exact (trailFaceEquiv ht).symm_apply_apply c.position
  · rfl

theorem cornerToTrail_injective (ht : IsSupportTrail S.incidence table a t) :
    Function.Injective (cornerToTrail ht) := by
  intro c d h
  have hh := congrArg (cornerOfTrail ht) h
  simpa only [cornerOfTrail_toTrail] using hh

theorem cornerChord_toTrail (ht : IsSupportTrail S.incidence table a t) (c d : S.Corner) :
    cornerChord (cornerToTrail ht c) (cornerToTrail ht d) = c.chord d := by
  change orderedPair (trailFace ht ((trailFaceEquiv ht).symm c.face)).val
      (trailFace ht ((trailFaceEquiv ht).symm d.face)).val = orderedPair c.face.val d.face.val
  rw [trailFace_inverse ht, trailFace_inverse ht]

def trailCornerPartition (ht : IsSupportTrail S.incidence table a t) : Setoid S.Corner where
  r c d := cornerCopy ht (cornerToTrail ht c) = cornerCopy ht (cornerToTrail ht d)
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩

def supportTrailOriginalCut {rotations : VertexRotations}
    (h : IsNoncrossingSupportTrail S.incidence table a rotations t) : S.OriginalCut where
  partition := trailCornerPartition h.1
  same_vertex := by
    intro c d hcd
    exact congrArg (VertexCopy.originalVertex h.1) hcd
  rotations := rotations
  rotations_valid := h.2.1
  noncrossing := by
    intro c d e f he hcd hef hc hf _
    have hn := vertexCopy_classes_noninterlacing h
      (S.face_labels_bounded c.face c.vertex c.on_face) he
      (fun hh => hcd (cornerToTrail_injective h.1 hh))
      (fun hh => hef (cornerToTrail_injective h.1 hh)) hc hf
    change ¬ ChordsInterlace (rotations.getD c.vertex [])
      (cornerChord (cornerToTrail h.1 c) (cornerToTrail h.1 d))
      (cornerChord (cornerToTrail h.1 e) (cornerToTrail h.1 f)) at hn
    simpa only [cornerChord_toTrail] using hn
  retained := fun _ => False
  endpoints := by intro e he; exact False.elim he

def originalFacePointOfTrail (ht : IsSupportTrail S.incidence table a t)
    (x : TrailFacePoint ht S.geometry) : S.FacePoint :=
  ⟨trailFace ht x.1, x.2⟩

@[simp] theorem originalFacePointOfTrail_corner
    (ht : IsSupportTrail S.incidence table a t) (c : TrailCorner S.incidence t) :
    originalFacePointOfTrail ht (cornerFacePoint ht S.geometry c) =
      (cornerOfTrail ht c).facePoint := rfl

theorem originalCut_point_eq_of_trail_hinge {rotations : VertexRotations}
    (h : IsNoncrossingSupportTrail S.incidence table a rotations t)
    {x y : TrailFacePoint h.1 S.geometry} (hh : FacePointHinge h.1 S.geometry x y) :
    (supportTrailOriginalCut h).point (originalFacePointOfTrail h.1 x) =
      (supportTrailOriginalCut h).point (originalFacePointOfTrail h.1 y) := by
  let c := exitCorner h.1 x.1
  let d := entryCorner h.1 y.1
  have hx : x = cornerFacePoint h.1 S.geometry c :=
    TrailFacePoint.ext rfl hh.2.1
  have hy : y = cornerFacePoint h.1 S.geometry d :=
    TrailFacePoint.ext rfl hh.2.2
  have hcd : cornerCopy h.1 c = cornerCopy h.1 d := by
    apply (cornerCopy_eq_iff h.1 c d).mpr
    exact Or.inr (Or.inl (exitCorner_entryCorner_hinge h.1 x.1 y.1 hh.1))
  have hpartition : (supportTrailOriginalCut h).partition.r
      (cornerOfTrail h.1 c) (cornerOfTrail h.1 d) := by
    change cornerCopy h.1 (cornerToTrail h.1 (cornerOfTrail h.1 c)) =
      cornerCopy h.1 (cornerToTrail h.1 (cornerOfTrail h.1 d))
    simpa only [cornerToTrail_ofTrail] using hcd
  rw [hx, hy, originalFacePointOfTrail_corner, originalFacePointOfTrail_corner]
  exact Quot.sound (PolyhedralSurface.OriginalCut.Identifies.corner _ _ hpartition)

/-- Reindexing the previous whole-face quotient by the original face
labels gives a continuous surjection onto the general cut space. -/
def trailCutToOriginalCut {rotations : VertexRotations}
    (h : IsNoncrossingSupportTrail S.incidence table a rotations t) :
    VertexCutSpace h.1 S.geometry → (supportTrailOriginalCut h).Space :=
  Quot.lift (fun x => (supportTrailOriginalCut h).point (originalFacePointOfTrail h.1 x))
    (fun _ _ hh => originalCut_point_eq_of_trail_hinge h hh)

theorem continuous_trailCutToOriginalCut {rotations : VertexRotations}
    (h : IsNoncrossingSupportTrail S.incidence table a rotations t) :
    Continuous (trailCutToOriginalCut h) := by
  apply continuous_quot_lift
  apply continuous_sigma
  intro i
  exact (supportTrailOriginalCut h).continuous_faceToCut (trailFace h.1 i)

theorem trailCutToOriginalCut_surjective {rotations : VertexRotations}
    (h : IsNoncrossingSupportTrail S.incidence table a rotations t) :
    Function.Surjective (trailCutToOriginalCut h) := by
  intro q
  refine Quot.inductionOn q ?_
  rintro ⟨f, p⟩
  obtain ⟨i, rfl⟩ := trailFace_surjective h.1 f
  exact ⟨cutPoint h.1 S.geometry ⟨i, p⟩, rfl⟩

theorem supportTrailOriginalCut_connected {rotations : VertexRotations}
    (h : IsNoncrossingSupportTrail S.incidence table a rotations t) :
    ConnectedSpace (supportTrailOriginalCut h).Space := by
  letI : ConnectedSpace (VertexCutSpace h.1 S.geometry) :=
    vertexCutSpace_connected h.1 S.geometry S.face_count_pos S.polygon_connected
  have hc := isConnected_range (continuous_trailCutToOriginalCut h)
  rw [(trailCutToOriginalCut_surjective h).range_eq] at hc
  exact connectedSpace_iff_univ.mpr hc

theorem cornerPosition_toTrail (ht : IsSupportTrail S.incidence table a t)
    (place : Fin t.length → Plane → Plane) (c : S.Corner) :
    cornerPosition ht S.geometry place (cornerToTrail ht c) =
      place ((trailFaceEquiv ht).symm c.face) ((S.polygon c.face).vertex c.vertex) := by
  change place ((trailFaceEquiv ht).symm c.face)
      (S.geometry.vertex (trailFace ht ((trailFaceEquiv ht).symm c.face)) c.vertex) = _
  rw [trailFace_inverse ht]
  rfl

/-- Every geometrically supported checked noncrossing trail supplies a
witness of the unrestricted whole-face vertex-unfolding definition. -/
theorem supportTrail_hasVertexUnfolding (S : PolyhedralSurface)
    {table : List (List Model)} {a : Assignment} {t : Trail} {rotations : VertexRotations}
    (h : IsNoncrossingSupportTrail S.incidence table a rotations t)
    (hm : ModelsGeometricallySupported S.geometry table a) : HasVertexUnfolding S := by
  obtain ⟨place, hp⟩ := supportTrail_homeomorphic_placement h.1 S.geometry hm
  let place' : Fin S.incidence.faces.length → Plane → Plane :=
    fun f => place ((trailFaceEquiv h.1).symm f)
  refine ⟨{
    cut := supportTrailOriginalCut h
    place := place'
    rigid := ?_
    corner_agreement := ?_
    connected := supportTrailOriginalCut_connected h
    interiors_disjoint := ?_ }⟩
  · intro f p q
    exact hp.1 ((trailFaceEquiv h.1).symm f) p q
  · intro c d hcd
    have he := congrArg (VertexCopy.planarPosition h.1 S.geometry hp) hcd
    change cornerPosition h.1 S.geometry (fun i => place i) (cornerToTrail h.1 c) =
      cornerPosition h.1 S.geometry (fun i => place i) (cornerToTrail h.1 d) at he
    simpa only [cornerPosition_toTrail, place'] using he
  · intro f g hfg
    have hne : (trailFaceEquiv h.1).symm f ≠ (trailFaceEquiv h.1).symm g :=
      fun hh => hfg ((trailFaceEquiv h.1).symm.injective hh)
    have hd := hp.2.2 ((trailFaceEquiv h.1).symm f) ((trailFaceEquiv h.1).symm g) hne
    simpa only [trailFace_inverse, PolyhedralSurface.geometry, place'] using hd

end Ununfoldability.Vertex.Minima

end
