module

public import Ununfoldability.Vertex.Minima.CubeCompletion
public import Ununfoldability.Vertex.Minima.SurfaceSupportTrail

@[expose] public section

noncomputable section

namespace Ununfoldability.Vertex.Minima.CubeCompletion

open Set

/-- The supplemental cube residual is closed for actual polygon regions.
The model's strict-hull provenance supplies the four genuine extreme points. -/
theorem supported_trail (R : SpatialPolygonData entry.incidence)
    (hreal : ∀ f, FaceModelRealized R.geometry f
      (selectedModel (modelTable entry.incidence) original f.val))
    (hextreme : ∀ f, FaceModelHullExtreme R.geometry f
      (selectedModel (modelTable entry.incidence) original f.val)) :
    SupportedNoncrossingTrail R.geometry := by
  have hvertices : (faceVertices R.geometry firstFace : Set Plane) =
      ({R.geometry.vertex firstFace 0, R.geometry.vertex firstFace 3,
        R.geometry.vertex firstFace 2, R.geometry.vertex firstFace 4} : Set Plane) := by
    ext x
    change x ∈ ([0, 3, 2, 4].map (R.geometry.vertex firstFace)).toFinset ↔ _
    simp
  have hmodel : selectedModel (modelTable entry.incidence) original firstFace.val =
      fourPortModel [0, 3, 2, 4] := by decide +kernel
  have hp := extra_pair_available R.geometry (R.boundary firstFace)
    (by simpa only [hvertices] using R.face_hull firstFace) (by
      intro v hv
      have hmem : v ∈ (selectedModel (modelTable entry.incidence) original firstFace.val).hull := by
        rw [hmodel]
        exact hv
      simpa only [hvertices] using hextreme firstFace v hmem)
  apply supportedNoncrossingTrail_of_alternative R.geometry (modelTable entry.incidence)
    original rotations alternatives alternatives_checked (by simp [modelTable])
    (fun f => (hreal f).1)
  rcases hp with hp | hp
  · exact ⟨alternatives.getD 0 default, by decide +kernel, by decide +kernel, hp⟩
  · exact ⟨alternatives.getD 1 default, by decide +kernel, by decide +kernel, hp⟩

end Ununfoldability.Vertex.Minima.CubeCompletion

end
