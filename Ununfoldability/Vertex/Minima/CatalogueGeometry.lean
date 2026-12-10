module

public import Ununfoldability.Vertex.Minima.SurfaceSupportTrail
public import Ununfoldability.Vertex.Minima.ResidualSurfaceGeometry
public import Ununfoldability.Vertex.Minima.ResidualBand
public import Ununfoldability.Vertex.Minima.StrictRefinementGeometry
public import Ununfoldability.Vertex.Minima.CubeSurfaceGeometry
public import Ununfoldability.Vertex.Minima.SupportCatalogue
public import Ununfoldability.Vertex.Minima.Residuals

@[expose] public section

noncomputable section

/-! Actual geometry closes every branch of the support catalogue.
The census-to-arbitrary-surface bridge is separate. Uncompiled draft. -/

namespace Ununfoldability.Vertex.Minima

open Set

theorem refined_residual_supported (i : Fin 29) (S : PolyhedralSurface)
    (hinc : S.incidence = (ExactResidualData.entry i).incidence)
    (a : Assignment) (ha : a ∈ assignmentsFor (ExactResidualData.table i))
    (hreal : ∀ f : Fin S.incidence.faces.length,
      FaceModelRealized S.geometry f (selectedModel (ExactResidualData.table i) a f.val))
    (hextreme : ∀ f : Fin S.incidence.faces.length,
      FaceModelHullExtreme S.geometry f (selectedModel (ExactResidualData.table i) a f.val)) :
    SupportedNoncrossingTrail S.geometry := by
  rcases ExactResidualData.covered i a ha with ht | hhull | hcorner | hnotch | hextra
  · obtain ⟨t, _, ht⟩ := ht
    refine ⟨ExactResidualData.table i, a, ExactResidualData.rotations i, t, ?_, ?_⟩
    · rw [hinc]
      exact ht
    · exact fun f => (hreal f).1
  · apply False.elim
    apply surface_not_hullExcluded S (ExactResidualData.table i) a hreal
    simpa only [hinc] using hhull
  · apply False.elim
    apply surface_not_sharedTriangularCornerInput S (ExactResidualData.table i) a hreal
    simpa only [hinc] using hcorner
  · exact False.elim (ResidualBand.impossible i S hinc a ha hreal hnotch)
  · let R := (SpatialPolygonData.ofSurface S).cast hinc
    have hr : ∀ f, FaceModelRealized R.geometry f
        (selectedModel (ExactResidualData.table i) a f.val) :=
      SpatialPolygonData.cast_realized hinc (SpatialPolygonData.ofSurface S)
        (ExactResidualData.table i) a hreal
    have he : ∀ f, FaceModelHullExtreme R.geometry f
        (selectedModel (ExactResidualData.table i) a f.val) :=
      SpatialPolygonData.cast_extreme hinc (SpatialPolygonData.ofSurface S)
        (ExactResidualData.table i) a hextreme
    have htrail : SupportedNoncrossingTrail R.geometry :=
      supportedNoncrossingTrail_of_alternative R.geometry (ExactResidualData.table i) a
        (ExactResidualData.rotations i) (ExactResidualData.entry i).alternatives hextra.2
        (by simp [ExactResidualData.table, refinementTable])
        (fun f => (hr f).1) (ExactResidualData.extra_supported i a R hextra.1 hr he)
    exact SupportedNoncrossingTrail.of_cast hinc (SpatialPolygonData.ofSurface S) htrail

/-- Every actual conservative residual refines to a noncrossing trail.
The enlarged table includes every compatible strict support graph on
hulls with at least five vertices. -/
theorem conservative_residual_supported (i : Fin 29) (S : PolyhedralSurface)
    (hinc : S.incidence = (ExactResidualData.entry i).incidence)
    (ha : (ExactResidualData.entry i).original ∈ assignments S.incidence)
    (hmodels : ∀ f : Fin S.incidence.faces.length,
      FaceModelRealized S.geometry f
          (selectedModel (modelTable S.incidence) (ExactResidualData.entry i).original f.val) ∧
      FaceModelHullExtreme S.geometry f
          (selectedModel (modelTable S.incidence) (ExactResidualData.entry i).original f.val) ∧
      FaceModelStrict S.geometry f
          (selectedModel (modelTable S.incidence) (ExactResidualData.entry i).original f.val)) :
    SupportedNoncrossingTrail S.geometry := by
  obtain ⟨b, hb, hbm⟩ := exists_realized_strict_refinement_assignment S.geometry
    (ExactResidualData.entry i).original ha (fun f => (S.polygon f).simple_boundary)
    (surface_face_hull S) hmodels
  have htable : strictRefinementTable S.incidence (ExactResidualData.entry i).original =
      strictRefinementTable (ExactResidualData.entry i).incidence
        (ExactResidualData.entry i).original := by rw [hinc]
  rw [htable] at hb hbm
  rcases StrictRefinementData.all_covered i b hb with ht | hold
  · obtain ⟨t, _, ht⟩ := ht
    refine ⟨strictRefinementTable (ExactResidualData.entry i).incidence
      (ExactResidualData.entry i).original, b, StrictRefinementData.rotations.getD i.val [],
      t, ?_, fun f => (hbm f).1.1⟩
    rw [hinc]
    exact ht
  · obtain ⟨c, hc, hsame⟩ := hold
    apply refined_residual_supported i S hinc c hc
    · intro f
      let f' : Fin (ExactResidualData.entry i).incidence.faces.length :=
        ⟨f.val, by rw [← hinc]; exact f.isLt⟩
      have heq := hsame f'
      exact heq ▸ (hbm f).1
    · intro f
      let f' : Fin (ExactResidualData.entry i).incidence.faces.length :=
        ⟨f.val, by rw [← hinc]; exact f.isLt⟩
      have heq := hsame f'
      exact heq ▸ (hbm f).2

/-- An actual surface with any of the 2,907 listed incidence structures
has a supported noncrossing trail. All model choices and all residual
geometric alternatives are constructed inside the theorem. -/
theorem catalogue_surface_supported (e : Entry) (he : e ∈ SupportCatalogue.entries)
    (S : PolyhedralSurface) (hinc : S.incidence = e.incidence) :
    SupportedNoncrossingTrail S.geometry := by
  obtain ⟨a, ha, hmodels⟩ := exists_realized_strict_assignment_of_simple_boundaries
    S.geometry (fun f => (S.polygon f).simple_boundary) (surface_face_hull S)
  have hae : a ∈ assignments e.incidence := by simpa only [hinc] using ha
  obtain ⟨rotations, hnc⟩ := SupportCatalogue.entries_noncrossing e he
  have hcover := checkTreeEntry_noncrossing_sound e rotations
    (SupportCatalogue.entries_checked e he) hnc a hae
  rcases hcover with htrail | hhull | hcorner | hresidual
  · obtain ⟨t, ht⟩ := htrail
    have htable : modelTable S.incidence = modelTable e.incidence := by rw [hinc]
    refine ⟨modelTable e.incidence, a, rotations, t, ?_, ?_⟩
    · rw [hinc]
      exact ht
    · simpa only [htable] using
        (show ModelsGeometricallySupported S.geometry (modelTable S.incidence) a from
          fun f => (hmodels f).1.1)
  · exact False.elim ((surface_not_hullExcluded S (modelTable S.incidence) a
      (fun f => (hmodels f).1)) (by simpa only [hinc] using hhull))
  · exact False.elim ((surface_not_cubicCornerExcluded S a ha
      (fun f => (hmodels f).1)) (by simpa only [hinc] using hcorner))
  · rcases List.mem_append.mp he with hmain | hsupplemental
    · obtain ⟨r, hr, hrinc, hroriginal⟩ := residuals_matched e hmain a hresidual
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hr
      let i : Fin 29 := ⟨j.val, by simpa only [ResidualData.entries_size] using j.isLt⟩
      have hi : ExactResidualData.entry i = r := by
        exact (List.getD_eq_get ResidualData.entries default j).trans hj
      have hri : (ExactResidualData.entry i).incidence = e.incidence :=
        (congrArg ResidualEntry.incidence hi).trans hrinc
      have hoa : (ExactResidualData.entry i).original = a :=
        (congrArg ResidualEntry.original hi).trans hroriginal
      apply conservative_residual_supported i S (hinc.trans hri.symm)
      · simpa only [hoa] using ha
      · simpa only [hoa] using hmodels
    · obtain ⟨hecube, haoriginal⟩ := SupplementalData.only_cube_residual e hsupplemental a hresidual
      have hg : S.incidence = CubeCompletion.entry.incidence :=
        hinc.trans (congrArg Entry.incidence hecube)
      have haoriginal' : a = CubeCompletion.original := haoriginal
      have htable : modelTable S.incidence = modelTable CubeCompletion.entry.incidence := by
        rw [hg]
      have hr : ∀ f, FaceModelRealized S.geometry f
          (selectedModel (modelTable CubeCompletion.entry.incidence)
            CubeCompletion.original f.val) := by
        intro f
        simpa only [htable, haoriginal'] using (hmodels f).1
      have hx : ∀ f, FaceModelHullExtreme S.geometry f
          (selectedModel (modelTable CubeCompletion.entry.incidence)
            CubeCompletion.original f.val) := by
        intro f
        simpa only [htable, haoriginal'] using (hmodels f).2.1
      let R := (SpatialPolygonData.ofSurface S).cast hg
      have hrc := SpatialPolygonData.cast_realized hg (SpatialPolygonData.ofSurface S)
        (modelTable CubeCompletion.entry.incidence) CubeCompletion.original hr
      have hxc := SpatialPolygonData.cast_extreme hg (SpatialPolygonData.ofSurface S)
        (modelTable CubeCompletion.entry.incidence) CubeCompletion.original hx
      exact SupportedNoncrossingTrail.of_cast hg (SpatialPolygonData.ofSurface S)
        (CubeCompletion.supported_trail R hrc hxc)

theorem catalogue_surface_hasVertexUnfolding (e : Entry)
    (he : e ∈ SupportCatalogue.entries) (S : PolyhedralSurface)
    (hinc : S.incidence = e.incidence) : HasVertexUnfolding S :=
  SupportedNoncrossingTrail.hasVertexUnfolding S (catalogue_surface_supported e he S hinc)

end Ununfoldability.Vertex.Minima

end
