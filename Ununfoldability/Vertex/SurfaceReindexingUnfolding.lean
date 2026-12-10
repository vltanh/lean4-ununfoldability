module

public import Ununfoldability.Vertex.SurfaceReindexingRotations
public import Ununfoldability.Vertex.VertexUnfolding

@[expose] public section

noncomputable section

/-!
# Transporting an arbitrary intact-face unfolding

The corner partition and cyclic vertex links are pulled back through the
actual face and vertex bijections. The same rigid maps act on the same
filled planar regions. Retained corner identifications already connect
the entire cut, including when the source unfolding retained whole edges,
so the transported cut may cut every edge interior. Uncompiled draft.
-/

namespace Ununfoldability.Vertex

open Set Minima

namespace SurfaceReindexing

variable {S T : PolyhedralSurface} (R : SurfaceReindexing S T)

def cornerEquiv : S.Corner ≃ T.Corner where
  toFun c := ⟨R.face c.face, R.vertex c.vertex, (R.cycle_mem c.face c.vertex).mp c.on_face⟩
  invFun c := ⟨R.face.symm c.face, R.vertex.symm c.vertex, by
    apply (R.cycle_mem (R.face.symm c.face) (R.vertex.symm c.vertex)).mpr
    simpa only [Equiv.apply_symm_apply] using c.on_face⟩
  left_inv c := by
    apply PolyhedralSurface.Corner.ext
    · exact R.face.symm_apply_apply c.face
    · exact R.vertex.symm_apply_apply c.vertex
  right_inv c := by
    apply PolyhedralSurface.Corner.ext
    · exact R.face.apply_symm_apply c.face
    · exact R.vertex.apply_symm_apply c.vertex

@[simp] theorem cornerEquiv_face (c : S.Corner) :
    (R.cornerEquiv c).face = R.face c.face := rfl

@[simp] theorem cornerEquiv_vertex (c : S.Corner) :
    (R.cornerEquiv c).vertex = R.vertex c.vertex := rfl

@[simp] theorem cornerEquiv_symm_face (c : T.Corner) :
    (R.cornerEquiv.symm c).face = R.face.symm c.face := rfl

@[simp] theorem cornerEquiv_symm_vertex (c : T.Corner) :
    (R.cornerEquiv.symm c).vertex = R.vertex.symm c.vertex := rfl

def pullbackPartition (C : T.OriginalCut) : Setoid S.Corner where
  r c d := C.partition.r (R.cornerEquiv c) (R.cornerEquiv d)
  iseqv := ⟨fun c => C.partition.refl (R.cornerEquiv c),
    fun h => C.partition.symm h, fun h k => C.partition.trans h k⟩

theorem pullbackPartition_noncrossing (C : T.OriginalCut) :
    S.NoncrossingCornerPartition (R.pullbackRotations C.rotations) (R.pullbackPartition C) := by
  intro c d e f he hcd hef hrelcd hrelef hrelce
  have he' : (R.cornerEquiv e).vertex = (R.cornerEquiv c).vertex :=
    congrArg R.vertex he
  have hcd' : R.cornerEquiv c ≠ R.cornerEquiv d :=
    fun h => hcd (R.cornerEquiv.injective h)
  have hef' : R.cornerEquiv e ≠ R.cornerEquiv f :=
    fun h => hef (R.cornerEquiv.injective h)
  have hn := C.noncrossing (R.cornerEquiv c) (R.cornerEquiv d)
    (R.cornerEquiv e) (R.cornerEquiv f) he' hcd' hef' hrelcd hrelef hrelce
  have hv : c.vertex < S.incidence.vertices :=
    S.face_labels_bounded c.face c.vertex c.on_face
  intro hcross
  apply hn
  exact (R.chordsInterlace_pullback C.rotations hv c.face d.face e.face f.face).mp hcross

/-- The transported cut retains exactly the pulled-back corner partition.
Cutting edge interiors preserves its face-connectivity graph. -/
def pullbackCut (C : T.OriginalCut) : S.OriginalCut where
  partition := R.pullbackPartition C
  same_vertex := by
    intro c d hcd
    apply R.vertex.injective
    exact C.same_vertex (R.cornerEquiv c) (R.cornerEquiv d) hcd
  rotations := R.pullbackRotations C.rotations
  rotations_valid := R.pullbackRotations_valid C.rotations_valid
  noncrossing := R.pullbackPartition_noncrossing C
  retained := fun _ => False
  endpoints := by
    intro e he
    exact False.elim he

theorem pullbackCut_adjacent (C : T.OriginalCut) (f g : Fin S.incidence.faces.length) :
    (R.pullbackCut C).Adjacent f g ↔ C.Adjacent (R.face f) (R.face g) := by
  constructor
  · rintro ⟨c, d, hcf, hdg, hcd⟩
    exact ⟨R.cornerEquiv c, R.cornerEquiv d,
      congrArg R.face hcf, congrArg R.face hdg, hcd⟩
  · rintro ⟨c, d, hcf, hdg, hcd⟩
    refine ⟨R.cornerEquiv.symm c, R.cornerEquiv.symm d, ?_, ?_, ?_⟩
    · change R.face.symm c.face = f
      rw [hcf, Equiv.symm_apply_apply]
    · change R.face.symm d.face = g
      rw [hdg, Equiv.symm_apply_apply]
    · change C.partition.r (R.cornerEquiv (R.cornerEquiv.symm c))
        (R.cornerEquiv (R.cornerEquiv.symm d))
      simpa only [Equiv.apply_symm_apply] using hcd

theorem pullbackCut_faces_connected (C : T.OriginalCut)
    (hC : ∀ f g, Relation.ReflTransGen C.Adjacent f g) :
    ∀ f g, Relation.ReflTransGen (R.pullbackCut C).Adjacent f g := by
  intro f g
  have hstep : ∀ a b, C.Adjacent a b →
      (R.pullbackCut C).Adjacent (R.face.symm a) (R.face.symm b) := by
    intro a b hab
    apply (R.pullbackCut_adjacent C (R.face.symm a) (R.face.symm b)).mpr
    simpa only [Equiv.apply_symm_apply] using hab
  have hp := Relation.ReflTransGen.lift R.face.symm hstep
    (R.face f) (R.face g) (hC (R.face f) (R.face g))
  simpa only [Function.onFun, Equiv.symm_apply_apply] using hp

def pullbackUnfolding (U : VertexUnfolding T) : VertexUnfolding S where
  cut := R.pullbackCut U.cut
  place f := U.place (R.face f)
  rigid f := U.rigid (R.face f)
  corner_agreement := by
    intro c d hcd
    have h := U.corner_agreement (R.cornerEquiv c) (R.cornerEquiv d) hcd
    simpa only [cornerEquiv_face, cornerEquiv_vertex, R.planar_vertex_eq] using h
  connected := (R.pullbackCut U.cut).connectedSpace_of_faces_connected
    (R.pullbackCut_faces_connected U.cut U.retained_corners_connect_faces)
  interiors_disjoint := by
    intro f g hfg
    have h := U.interiors_disjoint (R.face f) (R.face g)
      (fun heq => hfg (R.face.injective heq))
    simpa only [R.region_eq f, R.region_eq g] using h

include R in
/-- Vertex unfoldability is invariant under the exact reindexing of the
original vertices and intact faces. This transports arbitrary unfoldings,
without a support-trail hypothesis. -/
theorem hasVertexUnfolding (hT : HasVertexUnfolding T) : HasVertexUnfolding S := by
  obtain ⟨U⟩ := hT
  exact ⟨R.pullbackUnfolding U⟩

end SurfaceReindexing

end Ununfoldability.Vertex

end
