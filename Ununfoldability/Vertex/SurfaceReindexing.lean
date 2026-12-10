module

public import Ununfoldability.Vertex.BoundaryReindexing
public import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

noncomputable section

/-!
# Relabeling an actual polyhedral surface

The vertex permutation and face bijection preserve all original boundary
edges, filled face regions, planar vertex positions, affine face charts,
and spatial vertex positions. These equalities are the data used to
transport arbitrary original-face cuts and rigid placements.
Uncompiled draft.
-/

namespace Ununfoldability.Vertex

open Set Minima

structure SurfaceReindexing (S T : PolyhedralSurface) where
  vertex : Equiv.Perm Nat
  face : Fin S.incidence.faces.length ≃ Fin T.incidence.faces.length
  vertex_mem : ∀ v, v < S.incidence.vertices ↔ vertex v < T.incidence.vertices
  cycle_mem : ∀ f v, v ∈ S.incidence.faces.getD f.val [] ↔
    vertex v ∈ T.incidence.faces.getD (face f).val []
  boundary_edge : ∀ f u v,
    boundaryEdge (S.incidence.faces.getD f.val []) u v = true ↔
      boundaryEdge (T.incidence.faces.getD (face f).val []) (vertex u) (vertex v) = true
  point_eq : ∀ v, T.point (vertex v) = S.point v
  chart_eq : ∀ f, T.chart (face f) = S.chart f
  region_eq : ∀ f, (T.polygon (face f)).region = (S.polygon f).region
  planar_vertex_eq : ∀ f v,
    (T.polygon (face f)).vertex (vertex v) = (S.polygon f).vertex v

theorem SurfaceReindexing.vertex_count {S T : PolyhedralSurface} (R : SurfaceReindexing S T) :
    S.incidence.vertices = T.incidence.vertices := by
  have hsets : (Finset.range S.incidence.vertices).image R.vertex =
      Finset.range T.incidence.vertices := by
    ext v
    constructor
    · intro hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_range.mpr ((R.vertex_mem u).mp (Finset.mem_range.mp hu))
    · intro hv
      refine Finset.mem_image.mpr ⟨R.vertex.symm v, ?_, R.vertex.apply_symm_apply v⟩
      apply Finset.mem_range.mpr
      apply (R.vertex_mem (R.vertex.symm v)).mpr
      simpa only [R.vertex.apply_symm_apply] using Finset.mem_range.mp hv
  have hcard := congrArg Finset.card hsets
  simpa only [Finset.card_image_of_injective _ R.vertex.injective, Finset.card_range] using hcard

theorem SurfaceReindexing.face_count {S T : PolyhedralSurface} (R : SurfaceReindexing S T) :
    S.incidence.faces.length = T.incidence.faces.length := by
  simpa only [Fintype.card_fin] using Fintype.card_congr R.face

namespace Minima.CellComplex

theorem face_index_injective {g : Incidence} (hg : g.WellFormed) :
    Function.Injective (fun f : Fin g.faces.length => face (g.faces.getD f.val [])) := by
  intro f h heq
  by_contra hne
  have hsets := congrArg (fun c : Face => c.biUnion id) heq
  simp only [face_vertices] at hsets
  have hsmall := hg.common_card_le_two f h hne
  rw [hsets, Finset.inter_self,
    List.toFinset_card_of_nodup (hg.cycle_at h).2.1] at hsmall
  have hlarge := (hg.cycle_at h).1
  omega

theorem face_index_mem (g : Incidence) (f : Fin g.faces.length) :
    face (g.faces.getD f.val []) ∈ (ofIncidence g).faces := by
  apply List.mem_toFinset.mpr
  apply List.mem_map.mpr
  refine ⟨g.faces.getD f.val [], ?_, rfl⟩
  rw [List.getD_eq_getElem g.faces [] f.isLt]
  exact List.getElem_mem f.isLt

theorem exists_face_index {g : Incidence} {c : Face} (hc : c ∈ (ofIncidence g).faces) :
    ∃ f : Fin g.faces.length, face (g.faces.getD f.val []) = c := by
  obtain ⟨cycle, hcycle, hcode⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
  obtain ⟨f, hf⟩ := List.mem_iff_get.mp hcycle
  refine ⟨f, ?_⟩
  rw [List.getD_eq_get g.faces [] f, hf]
  exact hcode

structure IncidenceRelabeling (g h : Incidence) where
  vertex : Equiv.Perm Nat
  face : Fin g.faces.length ≃ Fin h.faces.length
  vertices : (Finset.range g.vertices).image vertex = Finset.range h.vertices
  edges : ((g.edges.map pair).toFinset).image (renameEdge vertex) = (h.edges.map pair).toFinset
  face_boundary : ∀ f,
    CellComplex.face (h.faces.getD (face f).val []) =
      renameFace vertex (CellComplex.face (g.faces.getD f.val []))

def incidenceRelabelingOfRename {g h : Incidence} (hg : g.WellFormed) (hh : h.WellFormed)
    (σ : Equiv.Perm Nat) (hcode : rename σ (ofIncidence g) = ofIncidence h) :
    IncidenceRelabeling g h := by
  classical
  have hfaces : ((ofIncidence g).faces).image (renameFace σ) = (ofIncidence h).faces :=
    congrArg Complex.faces hcode
  have htarget : ∀ f : Fin g.faces.length, ∃ k : Fin h.faces.length,
      face (h.faces.getD k.val []) = renameFace σ (face (g.faces.getD f.val [])) := by
    intro f
    apply exists_face_index
    rw [← hfaces]
    exact Finset.mem_image.mpr ⟨_, face_index_mem g f, rfl⟩
  let faceMap : Fin g.faces.length → Fin h.faces.length := fun f => Classical.choose (htarget f)
  have hmap (f : Fin g.faces.length) :
      face (h.faces.getD (faceMap f).val []) = renameFace σ (face (g.faces.getD f.val [])) :=
    Classical.choose_spec (htarget f)
  have hinj : Function.Injective faceMap := by
    intro f k heq
    apply face_index_injective hg
    apply renameFace_injective σ.injective
    rw [← hmap f, ← hmap k, heq]
  have hsurj : Function.Surjective faceMap := by
    intro k
    have hmem := face_index_mem h k
    rw [← hfaces] at hmem
    obtain ⟨c, hc, hck⟩ := Finset.mem_image.mp hmem
    obtain ⟨f, hf⟩ := exists_face_index hc
    refine ⟨f, face_index_injective hh ?_⟩
    change face (h.faces.getD (faceMap f).val []) = face (h.faces.getD k.val [])
    rw [hmap f, hf]
    exact hck
  exact {
    vertex := σ
    face := Equiv.ofBijective faceMap ⟨hinj, hsurj⟩
    vertices := congrArg Complex.vertices hcode
    edges := congrArg Complex.edges hcode
    face_boundary := hmap }

def incidenceRelabelingOfIsomorphic {g h : Incidence}
    (hg : g.WellFormed) (hh : h.WellFormed)
    (hiso : Isomorphic (ofIncidence g) (ofIncidence h)) : IncidenceRelabeling g h :=
  incidenceRelabelingOfRename hg hh (Classical.choose hiso) (Classical.choose_spec hiso)

namespace IncidenceRelabeling

variable {g h : Incidence} (I : IncidenceRelabeling g h)

theorem vertex_mem (v : Nat) : v < g.vertices ↔ I.vertex v < h.vertices := by
  have hmem : I.vertex v ∈ Finset.range h.vertices ↔ v ∈ Finset.range g.vertices := by
    rw [← I.vertices]
    constructor
    · intro hv
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hv
      simpa only [I.vertex.injective heq] using hu
    · intro hv
      exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
  simpa only [Finset.mem_range] using hmem.symm

theorem inverse_vertex_mem (v : Nat) : v < h.vertices ↔ I.vertex.symm v < g.vertices := by
  simpa only [I.vertex.apply_symm_apply] using (I.vertex_mem (I.vertex.symm v)).symm

theorem cycle_mem (f : Fin g.faces.length) (v : Nat) :
    v ∈ g.faces.getD f.val [] ↔ I.vertex v ∈ h.faces.getD (I.face f).val [] := by
  simpa only [I.vertex.symm_apply_apply] using
    (cycle_mem_of_face_relabel I.vertex (I.face_boundary f) (I.vertex v)).symm

theorem inverse_cycle_mem (f : Fin h.faces.length) (v : Nat) :
    v ∈ h.faces.getD f.val [] ↔ I.vertex.symm v ∈ g.faces.getD (I.face.symm f).val [] := by
  simpa only [I.face.apply_symm_apply, I.vertex.apply_symm_apply] using
    (I.cycle_mem (I.face.symm f) (I.vertex.symm v)).symm

theorem boundary_edge (f : Fin g.faces.length) (u v : Nat) :
    boundaryEdge (g.faces.getD f.val []) u v = true ↔
      boundaryEdge (h.faces.getD (I.face f).val []) (I.vertex u) (I.vertex v) = true := by
  simpa only [I.vertex.symm_apply_apply] using
    (boundaryEdge_of_face_relabel I.vertex (I.face_boundary f) (I.vertex u) (I.vertex v)).symm

include I in
theorem vertex_count : g.vertices = h.vertices := by
  have hc := congrArg Finset.card I.vertices
  simpa only [Finset.card_image_of_injective _ I.vertex.injective, Finset.card_range] using hc

end IncidenceRelabeling

private theorem pair_mem_edges_iff {g : Incidence} (hg : g.WellFormed) (u v : Nat) :
    ({u, v} : Finset Nat) ∈ (ofIncidence g).edges ↔ orderedPair u v ∈ g.edges := by
  constructor
  · intro hmem
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
    have hends := (hg.edge_endpoints he).1.le
    have hordered : orderedPair e.1 e.2 = e := by
      ext <;> simp [orderedPair, min_eq_left hends, max_eq_right hends]
    have hsets := congrArg (fun s : Finset Nat => (s : Set Nat)) heq
    simp only [pair, Finset.coe_insert, Finset.coe_singleton, Set.pair_eq_pair_iff] at hsets
    rcases hsets with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · simpa only [← hu, ← hv, hordered] using he
    · simpa only [← hu, ← hv, Incidence.orderedPair_comm e.2 e.1, hordered] using he
  · intro he
    exact List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨orderedPair u v, he, pair_ordered_boundary u v⟩)

theorem IncidenceRelabeling.edge_mem_iff {g h : Incidence}
    (I : IncidenceRelabeling g h) (hg : g.WellFormed) (hh : h.WellFormed) (u v : Nat) :
    orderedPair u v ∈ g.edges ↔ orderedPair (I.vertex u) (I.vertex v) ∈ h.edges := by
  rw [← pair_mem_edges_iff hg, ← pair_mem_edges_iff hh]
  change ({u, v} : Finset Nat) ∈ (g.edges.map pair).toFinset ↔
    ({I.vertex u, I.vertex v} : Finset Nat) ∈ (h.edges.map pair).toFinset
  rw [← I.edges]
  have hpair : renameEdge I.vertex ({u, v} : Finset Nat) = {I.vertex u, I.vertex v} := by
    simp [renameEdge]
  rw [← hpair]
  constructor
  · intro he
    exact Finset.mem_image.mpr ⟨{u, v}, he, rfl⟩
  · intro he
    obtain ⟨e, he, heq⟩ := Finset.mem_image.mp he
    simpa only [renameEdge_injective I.vertex.injective heq] using he

theorem IncidenceRelabeling.threeConnected {g h : Incidence}
    (I : IncidenceRelabeling g h) (hg : g.WellFormed) (hh : h.WellFormed)
    (hconn : Ununfoldability.Vertex.ThreeConnected g) :
    Ununfoldability.Vertex.ThreeConnected h := by
  refine ⟨by simpa only [← I.vertex_count] using hconn.1, ?_⟩
  intro removed hr u hu hur v hv hvr
  let removed' := removed.image I.vertex.symm
  have hr' : removed'.card ≤ 2 := by
    simpa only [removed', Finset.card_image_of_injective _ I.vertex.symm.injective] using hr
  have hu' : I.vertex.symm u < g.vertices := (I.inverse_vertex_mem u).mp hu
  have hv' : I.vertex.symm v < g.vertices := (I.inverse_vertex_mem v).mp hv
  have hur' : I.vertex.symm u ∉ removed' := by simpa [removed'] using hur
  have hvr' : I.vertex.symm v ∉ removed' := by simpa [removed'] using hvr
  have hp := hconn.2 removed' hr' (I.vertex.symm u) hu' hur' (I.vertex.symm v) hv' hvr'
  have hmap : ∀ z, Relation.ReflTransGen (adjacentAway g removed') (I.vertex.symm u) z →
      Relation.ReflTransGen (adjacentAway h removed) u (I.vertex z) := by
    intro z hz
    induction hz with
    | refl => simpa using (Relation.ReflTransGen.refl (a := u))
    | @tail a b path step ih =>
      apply ih.tail
      refine ⟨(I.vertex_mem a).mp step.1, (I.vertex_mem b).mp step.2.1, ?_, ?_,
        (I.edge_mem_iff hg hh a b).mp step.2.2.2.2⟩
      · intro ha
        apply step.2.2.1
        simpa only [removed', I.vertex.symm_apply_apply] using
          (Finset.mem_image_of_mem I.vertex.symm ha)
      · intro hb
        apply step.2.2.2.1
        simpa only [removed', I.vertex.symm_apply_apply] using
          (Finset.mem_image_of_mem I.vertex.symm hb)
  simpa only [I.vertex.apply_symm_apply] using hmap (I.vertex.symm v) hp

end Minima.CellComplex

namespace PolyhedralSurface

variable (S : PolyhedralSurface) (g : Incidence) (hg : g.WellFormed)
  (I : Minima.CellComplex.IncidenceRelabeling S.incidence g)

def reindexPolygon (f : Fin g.faces.length) : PolygonRegion (g.faces.getD f.val []) :=
  (S.polygon (I.face.symm f)).reindexBoundary I.vertex
    (hg.cycle_at f).2.1 (hg.cycle_at f).1
    (by simpa only [I.face.apply_symm_apply] using I.face_boundary (I.face.symm f))

@[simp] theorem reindexPolygon_region (f : Fin g.faces.length) :
    (S.reindexPolygon g hg I f).region = (S.polygon (I.face.symm f)).region := rfl

@[simp] theorem reindexPolygon_vertex (f : Fin g.faces.length) (v : Nat) :
    (S.reindexPolygon g hg I f).vertex v =
      (S.polygon (I.face.symm f)).vertex (I.vertex.symm v) := rfl

private theorem reindex_point_image :
    (fun v => S.point (I.vertex.symm v)) '' (Finset.range g.vertices : Set Nat) =
      S.point '' (Finset.range S.incidence.vertices : Set Nat) := by
  ext p
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨I.vertex.symm v,
      Finset.mem_range.mpr ((I.inverse_vertex_mem v).mp (Finset.mem_range.mp hv)), rfl⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨I.vertex v,
      Finset.mem_range.mpr ((I.vertex_mem v).mp (Finset.mem_range.mp hv)), ?_⟩
    simp only [I.vertex.symm_apply_apply]

private theorem reindex_common_point_image (f h : Fin g.faces.length) :
    S.point '' ((Incidence.commonVertices
      (S.incidence.faces.getD (I.face.symm f).val [])
      (S.incidence.faces.getD (I.face.symm h).val [])).toFinset : Set Nat) =
    (fun v => S.point (I.vertex.symm v)) ''
      ((Incidence.commonVertices (g.faces.getD f.val [])
        (g.faces.getD h.val [])).toFinset : Set Nat) := by
  ext p
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hvmem : v ∈ S.incidence.faces.getD (I.face.symm f).val [] ∧
        v ∈ S.incidence.faces.getD (I.face.symm h).val [] := by
      simpa [Incidence.commonVertices] using hv
    refine ⟨I.vertex v, ?_, by simp only [I.vertex.symm_apply_apply]⟩
    have hvf : I.vertex v ∈ g.faces.getD f.val [] := by
      simpa only [I.face.apply_symm_apply] using (I.cycle_mem (I.face.symm f) v).mp hvmem.1
    have hvh : I.vertex v ∈ g.faces.getD h.val [] := by
      simpa only [I.face.apply_symm_apply] using (I.cycle_mem (I.face.symm h) v).mp hvmem.2
    simpa [Incidence.commonVertices] using And.intro hvf hvh
  · rintro ⟨v, hv, rfl⟩
    have hvmem : v ∈ g.faces.getD f.val [] ∧ v ∈ g.faces.getD h.val [] := by
      simpa [Incidence.commonVertices] using hv
    refine ⟨I.vertex.symm v, ?_, rfl⟩
    simpa [Incidence.commonVertices] using And.intro
      ((I.inverse_cycle_mem f v).mp hvmem.1) ((I.inverse_cycle_mem h v).mp hvmem.2)

theorem reindex_carrier :
    (⋃ f : Fin g.faces.length,
      S.chart (I.face.symm f) '' (S.reindexPolygon g hg I f).region) =
    (⋃ f : Fin S.incidence.faces.length, S.chart f '' (S.polygon f).region) := by
  ext p
  constructor
  · intro hp
    obtain ⟨f, hf⟩ := Set.mem_iUnion.mp hp
    exact Set.mem_iUnion.mpr ⟨I.face.symm f, hf⟩
  · intro hp
    obtain ⟨f, hf⟩ := Set.mem_iUnion.mp hp
    apply Set.mem_iUnion.mpr
    refine ⟨I.face f, ?_⟩
    change p ∈ S.chart (I.face.symm (I.face f)) '' (S.polygon (I.face.symm (I.face f))).region
    rwa [I.face.symm_apply_apply]

/-- The relabeled surface has exactly the original filled faces in
space. The target rotation list is ordinary checked incidence data; cuts
and unfoldings may later choose their own valid rotation system. -/
def reindex (rotations : VertexRotations) (hr : IsRotationSystem g rotations) :
    PolyhedralSurface where
  incidence := g
  incidence_wellFormed := hg
  graph_threeConnected := I.threeConnected S.incidence_wellFormed hg S.graph_threeConnected
  polygon := S.reindexPolygon g hg I
  point := fun v => S.point (I.vertex.symm v)
  point_injective := by
    intro u hu v hv heq
    apply I.vertex.symm.injective
    exact S.point_injective
      (Finset.mem_range.mpr ((I.inverse_vertex_mem u).mp (Finset.mem_range.mp hu)))
      (Finset.mem_range.mpr ((I.inverse_vertex_mem v).mp (Finset.mem_range.mp hv))) heq
  full_span := by
    rw [S.reindex_point_image g I]
    exact S.full_span
  chart := fun f => S.chart (I.face.symm f)
  chart_isometric := fun f => S.chart_isometric (I.face.symm f)
  chart_vertex := by
    intro f v hv
    change S.chart (I.face.symm f) ((S.polygon (I.face.symm f)).vertex (I.vertex.symm v)) = _
    exact S.chart_vertex (I.face.symm f) (I.vertex.symm v) ((I.inverse_cycle_mem f v).mp hv)
  pair_intersection := by
    intro f h hfh
    have hsource : I.face.symm f ≠ I.face.symm h := fun heq => hfh (I.face.symm.injective heq)
    change S.chart (I.face.symm f) '' (S.polygon (I.face.symm f)).region ∩
      S.chart (I.face.symm h) '' (S.polygon (I.face.symm h)).region = _
    rw [S.pair_intersection _ _ hsource]
    unfold commonSpatialCell
    rw [S.reindex_common_point_image g I f h]
  sphere := ⟨(Homeomorph.setCongr (reindex_carrier S g hg I)).trans (Classical.choice S.sphere)⟩
  rotations := rotations
  rotations_valid := hr

def reindexing (rotations : VertexRotations) (hr : IsRotationSystem g rotations) :
    SurfaceReindexing S (S.reindex g hg I rotations hr) where
  vertex := I.vertex
  face := I.face
  vertex_mem := I.vertex_mem
  cycle_mem := I.cycle_mem
  boundary_edge := I.boundary_edge
  point_eq := by intro v; change S.point (I.vertex.symm (I.vertex v)) = _; simp
  chart_eq := by intro f; change S.chart (I.face.symm (I.face f)) = _; simp
  region_eq := by
    intro f
    change (S.reindexPolygon g hg I (I.face f)).region = _
    rw [reindexPolygon_region, I.face.symm_apply_apply]
  planar_vertex_eq := by
    intro f v
    change (S.reindexPolygon g hg I (I.face f)).vertex (I.vertex v) = _
    rw [reindexPolygon_vertex, I.face.symm_apply_apply, I.vertex.symm_apply_apply]

end PolyhedralSurface

/-- A complete cell-code isomorphism relabels an actual surface while
preserving all intact face geometry. This is the census-to-surface bridge. -/
theorem exists_surface_reindexing (S : PolyhedralSurface) (g : Incidence)
    (hg : g.WellFormed) (rotations : VertexRotations) (hr : IsRotationSystem g rotations)
    (hiso : Minima.CellComplex.Isomorphic (Minima.CellComplex.ofIncidence S.incidence)
      (Minima.CellComplex.ofIncidence g)) :
    ∃ T : PolyhedralSurface, T.incidence = g ∧ Nonempty (SurfaceReindexing S T) := by
  let I := Minima.CellComplex.incidenceRelabelingOfIsomorphic S.incidence_wellFormed hg hiso
  exact ⟨S.reindex g hg I rotations hr, rfl, ⟨S.reindexing g hg I rotations hr⟩⟩

end Ununfoldability.Vertex

end
