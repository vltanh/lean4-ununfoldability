module

public import Ununfoldability.Vertex.SevenFaceExample
public import Ununfoldability.Vertex.VertexUnfolding

@[expose] public section

noncomputable section

/-!
# The explicit seven-face sphere has no vertex unfolding

The obstruction applies to arbitrary original corner partitions and
retained original edges.  Topological connectivity of the whole-face
quotient forces a path of retained original vertex hinges.  The rigid
overlap theorems forbid every hinge crossing the light/dark face partition.
No trail-shape or local noncrossing restriction is needed for this negative
argument.  Uncompiled draft.
-/

namespace Ununfoldability.Vertex.SevenFace

open Set Minima

theorem surface_has_no_vertex_unfolding : ¬ HasVertexUnfolding surface := by
  rintro ⟨U⟩
  apply no_connected_original_hinge_layout U.place U.rigid
  · intro f g hfg
    simpa only [surface, surfacePolygon_region] using U.interiors_disjoint f g hfg
  · intro f g
    apply Relation.ReflTransGen.mono ?_ f g (U.retained_corners_connect_faces f g)
    intro f g hfg
    obtain ⟨c, d, rfl, rfl, hcd⟩ := hfg
    have hv := U.cut.same_vertex c d hcd
    have hd : c.vertex ∈ faceCycle d.face := by
      rw [hv]
      exact d.on_face
    refine ⟨c.vertex, c.on_face, hd, ?_⟩
    have hp := U.corner_agreement c d hcd
    have hp' : U.place c.face (faceVertex c.face c.vertex) =
        U.place d.face (faceVertex d.face d.vertex) := by
      let f : Fin 7 := c.face
      let g : Fin 7 := d.face
      have hc := congrArg (U.place c.face) (surfacePolygon_vertex f c.vertex)
      have hd := congrArg (U.place d.face) (surfacePolygon_vertex g d.vertex)
      exact (hc.symm.trans hp).trans hd
    simpa only [hv] using hp'

theorem exists_seven_face_ununfoldable_surface :
    ∃ S : PolyhedralSurface, S.incidence.faces.length = 7 ∧ ¬ HasVertexUnfolding S :=
  ⟨surface, surface_faces, surface_has_no_vertex_unfolding⟩

end Ununfoldability.Vertex.SevenFace

end
