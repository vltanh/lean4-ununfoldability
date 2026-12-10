module

public import Ununfoldability.Vertex.TrailVertexUnfolding
public import Ununfoldability.Vertex.Minima.SpatialPolygonData

@[expose] public section

noncomputable section

/-! A uniform output for the geometric certificate branches. It retains
the actual supported models and the exact noncrossing trail. The final
conversion gives a connected quotient of all intact faces. Uncompiled draft. -/

namespace Ununfoldability.Vertex.Minima

def SupportedNoncrossingTrail {g : Incidence} (geom : FaceGeometry g) : Prop :=
  ∃ (table : List (List Model)) (a : Assignment) (rotations : VertexRotations) (t : Trail),
    IsNoncrossingSupportTrail g table a rotations t ∧
      ModelsGeometricallySupported geom table a

theorem SupportedNoncrossingTrail.hasVertexUnfolding (S : PolyhedralSurface)
    (h : SupportedNoncrossingTrail S.geometry) : HasVertexUnfolding S := by
  obtain ⟨table, a, rotations, t, ht, hm⟩ := h
  exact supportTrail_hasVertexUnfolding S ht hm

theorem SupportedNoncrossingTrail.of_cast {g h : Incidence}
    (heq : g = h) (R : SpatialPolygonData g)
    (ht : SupportedNoncrossingTrail (R.cast heq).geometry) :
    SupportedNoncrossingTrail R.geometry := by
  cases heq
  exact ht

theorem supportedNoncrossingTrail_of_alternative {g : Incidence}
    (geom : FaceGeometry g) (table : List (List Model)) (a : Assignment)
    (rotations : VertexRotations) (alternatives : List Alternative)
    (hchecked : HasAlternativeTrailsWith
      (fun t => IsRotationSystem g rotations ∧ NoninterlacingTrail rotations t)
      g table a alternatives)
    (hlen : table.length = g.faces.length)
    (hm : ModelsGeometricallySupported geom table a)
    (hextra : ∃ w ∈ alternatives, ∃ hf : w.extra.face < g.faces.length,
      GeometricSupportPair geom ⟨w.extra.face, hf⟩ w.extra.entry w.extra.exit) :
    SupportedNoncrossingTrail geom := by
  obtain ⟨w, hw, hf, hp⟩ := hextra
  obtain ⟨hvalid, hr, hn⟩ := hchecked.2 w hw
  exact ⟨augmentTable table a w.extra, List.replicate table.length 0,
    rotations, w.trail, ⟨hvalid.2.2.2.2, hr, hn⟩,
    modelsGeometricallySupported_augmentTable geom table a w.extra hlen hm hf hp⟩

theorem surface_not_hullExcluded (S : PolyhedralSurface)
    (table : List (List Model)) (a : Assignment)
    (hreal : ∀ f, FaceModelRealized S.geometry f (selectedModel table a f.val)) :
    ¬ HullExcluded S.incidence table a :=
  not_hullExcluded_of_local_hulls S.point_injective S.full_span
    (localHullOmissions_of_affine_charts S.geometry table a S.point S.chart
      S.chart_vertex S.face_labels_bounded hreal)

end Ununfoldability.Vertex.Minima

end
