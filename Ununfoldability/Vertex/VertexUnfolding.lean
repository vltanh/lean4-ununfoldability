module

public import Ununfoldability.Vertex.PolyhedralSurface
public import Ununfoldability.Vertex.RigidPlaneMaps
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Connected.TotallyDisconnected

@[expose] public section

noncomputable section

/-!
# General vertex unfoldings of intact original faces

A cut chooses an arbitrary noncrossing partition of the original face
corners at each vertex and an arbitrary set of retained whole original
edges.  An edge may be retained only when its two endpoint identifications
are present in the chosen corner partition.  The source is the topological
quotient of all points of all original faces by precisely these generators.

A vertex unfolding is a connected such quotient with Euclidean rigid face
placements that agree on the chosen corners and have disjoint interiors.
Agreement on every point of a retained edge follows from rigidity.  The
definition has no trail, matching, support pair, or certificate restriction.
The whole-face quotient, its spatial map, its planar map, and the embeddings
of the original faces are constructed below.  Uncompiled draft.
-/

namespace Ununfoldability.Vertex

open Set Topology Minima

namespace PolyhedralSurface

variable (S : PolyhedralSurface)

theorem face_count_pos : 0 < S.incidence.faces.length := by
  have h := S.counts.vertices_le_twice_faces_sub_four
  change S.incidence.vertices + 4 ≤ 2 * S.incidence.faces.length at h
  omega

theorem polygon_connected (f : Fin S.incidence.faces.length) :
    IsConnected (S.polygon f).region := by
  rw [← (S.polygon f).closure_interior]
  exact (S.polygon f).interior_connected.closure

/-- One occurrence of an original vertex on an original intact face. -/
structure Corner where
  face : Fin S.incidence.faces.length
  vertex : Nat
  on_face : vertex ∈ S.incidence.faces.getD face.val []

@[ext] theorem Corner.ext {S : PolyhedralSurface} {c d : S.Corner} (hf : c.face = d.face)
    (hv : c.vertex = d.vertex) : c = d := by
  cases c
  cases d
  cases hf
  cases hv
  rfl

def Corner.chord {S : PolyhedralSurface} (c d : S.Corner) : Pair := orderedPair c.face.val d.face.val

abbrev FacePoint := Σ f : Fin S.incidence.faces.length, (S.polygon f).region

def Corner.facePoint {S : PolyhedralSurface} (c : S.Corner) : S.FacePoint :=
  ⟨c.face, (S.polygon c.face).vertex c.vertex,
    (S.polygon c.face).vertex_mem c.vertex c.on_face⟩

theorem boundaryEdge_endpoints_mem {cycle : List Nat} {u v : Nat}
    (h : boundaryEdge cycle u v = true) : u ∈ cycle ∧ v ∈ cycle := by
  obtain ⟨i, hi, hends⟩ := (boundaryEdge_true_iff cycle u v).mp h
  have hn : (i + 1) % cycle.length < cycle.length := Nat.mod_lt _ (Nat.zero_lt_of_lt hi)
  rcases hends with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · exact ⟨hu ▸ polygon_getD_mem cycle i hi, hv ▸ polygon_getD_mem cycle _ hn⟩
  · exact ⟨hu ▸ polygon_getD_mem cycle _ hn, hv ▸ polygon_getD_mem cycle i hi⟩

/-- Two actual original boundary edges with the same original endpoints.
The orientation of the endpoint labels is arbitrary. -/
structure CommonEdge where
  first : Fin S.incidence.faces.length
  second : Fin S.incidence.faces.length
  distinct : first ≠ second
  start : Nat
  finish : Nat
  first_boundary : boundaryEdge (S.incidence.faces.getD first.val []) start finish = true
  second_boundary : boundaryEdge (S.incidence.faces.getD second.val []) start finish = true

namespace CommonEdge

variable {S} (e : S.CommonEdge)

def firstStart : S.Corner :=
  ⟨e.first, e.start, (boundaryEdge_endpoints_mem e.first_boundary).1⟩

def firstFinish : S.Corner :=
  ⟨e.first, e.finish, (boundaryEdge_endpoints_mem e.first_boundary).2⟩

def secondStart : S.Corner :=
  ⟨e.second, e.start, (boundaryEdge_endpoints_mem e.second_boundary).1⟩

def secondFinish : S.Corner :=
  ⟨e.second, e.finish, (boundaryEdge_endpoints_mem e.second_boundary).2⟩

def firstPoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : S.FacePoint :=
  ⟨e.first, AffineMap.lineMap ((S.polygon e.first).vertex e.start)
    ((S.polygon e.first).vertex e.finish) t,
    (S.polygon e.first).isClosed.frontier_subset
      ((S.polygon e.first).boundary_segment_subset_frontier e.start e.finish e.first_boundary
        (lineMap_mem_segment ℝ _ _ ht))⟩

def secondPoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : S.FacePoint :=
  ⟨e.second, AffineMap.lineMap ((S.polygon e.second).vertex e.start)
    ((S.polygon e.second).vertex e.finish) t,
    (S.polygon e.second).isClosed.frontier_subset
      ((S.polygon e.second).boundary_segment_subset_frontier e.start e.finish e.second_boundary
        (lineMap_mem_segment ℝ _ _ ht))⟩

end CommonEdge

/-- Distinct blocks of the corner partition cannot alternate in the
original cyclic link.  A block may contain any number of incident faces. -/
def NoncrossingCornerPartition (rotations : VertexRotations) (partition : Setoid S.Corner) : Prop :=
  ∀ c d e f : S.Corner, e.vertex = c.vertex → c ≠ d → e ≠ f →
    partition.r c d → partition.r e f → ¬ partition.r c e →
    ¬ ChordsInterlace (rotations.getD c.vertex []) (c.chord d) (e.chord f)

/-- The finite cutting choices.  Retaining a whole original edge also
retains its original endpoint corners. -/
structure OriginalCut where
  partition : Setoid S.Corner
  same_vertex : ∀ c d, partition.r c d → c.vertex = d.vertex
  rotations : VertexRotations
  rotations_valid : IsRotationSystem S.incidence rotations
  noncrossing : S.NoncrossingCornerPartition rotations partition
  retained : S.CommonEdge → Prop
  endpoints : ∀ e, retained e →
    partition.r e.firstStart e.secondStart ∧ partition.r e.firstFinish e.secondFinish

namespace OriginalCut

variable {S} (C : S.OriginalCut)

/-- The only generating identifications: chosen original vertex copies,
and every point of a chosen whole original edge. -/
inductive Identifies : S.FacePoint → S.FacePoint → Prop
  | corner (c d : S.Corner) (h : C.partition.r c d) :
      Identifies c.facePoint d.facePoint
  | edge (e : S.CommonEdge) (he : C.retained e) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Identifies (e.firstPoint t ht) (e.secondPoint t ht)

abbrev Space := Quot C.Identifies

def point (x : S.FacePoint) : C.Space := Quot.mk C.Identifies x

def faceToCut (f : Fin S.incidence.faces.length) : (S.polygon f).region → C.Space :=
  fun p => C.point ⟨f, p⟩

theorem continuous_point : Continuous C.point := continuous_quot_mk

theorem continuous_faceToCut (f : Fin S.incidence.faces.length) :
    Continuous (C.faceToCut f) := C.continuous_point.comp continuous_sigmaMk

theorem iUnion_range_faceToCut :
    (⋃ f, range (C.faceToCut f)) = (univ : Set C.Space) := by
  ext q
  constructor
  · intro _
    trivial
  · intro _
    refine Quot.inductionOn q ?_
    rintro ⟨f, p⟩
    exact mem_iUnion.mpr ⟨f, p, rfl⟩

/-- Face adjacency uses retained original corners, not accidental contacts
between unrelated points after planar placement. -/
def Adjacent (f g : Fin S.incidence.faces.length) : Prop :=
  ∃ c d : S.Corner, c.face = f ∧ d.face = g ∧ C.partition.r c d

theorem adjacent_symm {f g : Fin S.incidence.faces.length} (h : C.Adjacent f g) :
    C.Adjacent g f := by
  obtain ⟨c, d, hcf, hdg, hcd⟩ := h
  exact ⟨d, c, hdg, hcf, C.partition.symm hcd⟩

theorem adjacent_of_identifies {x y : S.FacePoint} (h : C.Identifies x y) :
    C.Adjacent x.1 y.1 := by
  cases h with
  | corner c d hcd => exact ⟨c, d, rfl, rfl, hcd⟩
  | edge e he t ht => exact ⟨e.firstStart, e.secondStart, rfl, rfl, (C.endpoints e he).1⟩

theorem face_intersection_of_adjacent {f g : Fin S.incidence.faces.length}
    (h : C.Adjacent f g) : (range (C.faceToCut f) ∩ range (C.faceToCut g)).Nonempty := by
  obtain ⟨c, d, rfl, rfl, hcd⟩ := h
  exact ⟨C.point c.facePoint, ⟨c.facePoint.2, rfl⟩,
    ⟨d.facePoint.2, (Quot.sound (Identifies.corner c d hcd)).symm⟩⟩

theorem connectedSpace_of_faces_connected
    (h : ∀ f g, Relation.ReflTransGen C.Adjacent f g) : ConnectedSpace C.Space := by
  letI : Nonempty (Fin S.incidence.faces.length) := ⟨⟨0, S.face_count_pos⟩⟩
  have hf (f : Fin S.incidence.faces.length) : IsConnected (range (C.faceToCut f)) := by
    letI : ConnectedSpace (S.polygon f).region :=
      isConnected_iff_connectedSpace.mp (S.polygon_connected f)
    exact isConnected_range (C.continuous_faceToCut f)
  have hc : IsConnected (⋃ f, range (C.faceToCut f)) := by
    apply IsConnected.iUnion_of_reflTransGen hf
    intro f g
    exact Relation.ReflTransGen.mono
      (fun _ _ hadj => C.face_intersection_of_adjacent hadj) f g (h f g)
  rw [C.iUnion_range_faceToCut] at hc
  exact connectedSpace_iff_univ.mpr hc

def componentIndicator (f : Fin S.incidence.faces.length) : C.Space → Bool := by
  classical
  refine Quot.lift
    (fun x : S.FacePoint => decide (Relation.ReflTransGen C.Adjacent f x.1)) ?_
  intro x y hxy
  have ha := C.adjacent_of_identifies hxy
  apply decide_eq_decide.mpr
  exact ⟨fun h => h.tail ha, fun h => h.tail (C.adjacent_symm ha)⟩

theorem continuous_componentIndicator (f : Fin S.incidence.faces.length) :
    Continuous (C.componentIndicator f) := by
  classical
  unfold componentIndicator
  apply continuous_quot_lift (r := C.Identifies)
  apply (continuous_sigma_iff (X := Bool)).mpr
  intro g
  change Continuous (fun _ : (S.polygon g).region => decide (Relation.ReflTransGen C.Adjacent f g))
  exact continuous_const

/-- Actual topological connectivity forces the graph of retained original
corners to be connected.  The proof separates any two graph components
by a continuous Boolean function on the whole-face quotient. -/
theorem faces_connected_of_connectedSpace [ConnectedSpace C.Space] :
    ∀ f g, Relation.ReflTransGen C.Adjacent f g := by
  classical
  intro f g
  obtain ⟨p, hp⟩ := (S.polygon f).interior_nonempty
  obtain ⟨q, hq⟩ := (S.polygon g).interior_nonempty
  have he := (C.continuous_componentIndicator f).isConst_of_preconnectedSpace
    (C.faceToCut f ⟨p, interior_subset hp⟩)
    (C.faceToCut g ⟨q, interior_subset hq⟩)
  have htrue : C.componentIndicator f (C.faceToCut f ⟨p, interior_subset hp⟩) = true := by
    change decide (Relation.ReflTransGen C.Adjacent f f) = true
    exact decide_eq_true Relation.ReflTransGen.refl
  have htarget : decide (Relation.ReflTransGen C.Adjacent f g) = true := he.symm.trans htrue
  exact of_decide_eq_true htarget

theorem connectedSpace_iff_faces_connected : ConnectedSpace C.Space ↔
    ∀ f g, Relation.ReflTransGen C.Adjacent f g := by
  constructor
  · intro h
    letI := h
    exact C.faces_connected_of_connectedSpace
  · exact C.connectedSpace_of_faces_connected

theorem spatial_agreement {x y : S.FacePoint} (h : C.Identifies x y) :
    S.chart x.1 x.2.val = S.chart y.1 y.2.val := by
  cases h with
  | corner c d hcd =>
    change S.chart c.face ((S.polygon c.face).vertex c.vertex) =
      S.chart d.face ((S.polygon d.face).vertex d.vertex)
    rw [S.chart_vertex c.face c.vertex c.on_face,
      S.chart_vertex d.face d.vertex d.on_face, C.same_vertex c d hcd]
  | edge e he t ht =>
    change S.chart e.first (AffineMap.lineMap _ _ t) =
      S.chart e.second (AffineMap.lineMap _ _ t)
    rw [(S.chart e.first).apply_lineMap, (S.chart e.second).apply_lineMap,
      S.chart_vertex e.first e.start e.firstStart.on_face,
      S.chart_vertex e.first e.finish e.firstFinish.on_face,
      S.chart_vertex e.second e.start e.secondStart.on_face,
      S.chart_vertex e.second e.finish e.secondFinish.on_face]

def originalMap : C.Space → Minima.Space :=
  Quot.lift (fun x : S.FacePoint => S.chart x.1 x.2.val)
    (fun _ _ h => C.spatial_agreement h)

theorem continuous_originalMap : Continuous C.originalMap := by
  apply continuous_quot_lift
  apply continuous_sigma
  intro f
  exact (S.chart f).continuous_of_finiteDimensional.comp continuous_subtype_val

@[simp] theorem originalMap_faceToCut (f : Fin S.incidence.faces.length)
    (p : (S.polygon f).region) : C.originalMap (C.faceToCut f p) = S.chart f p.val := rfl

end OriginalCut

end PolyhedralSurface

/-- A connected cut of the intact original faces, with nonoverlapping
Euclidean rigid placements agreeing at all retained original corners.
There is no restriction on the shape of the retained incidence graph. -/
structure VertexUnfolding (S : PolyhedralSurface) where
  cut : S.OriginalCut
  place : Fin S.incidence.faces.length → Plane → Plane
  rigid : ∀ f p q, euclideanSq (place f p) (place f q) = euclideanSq p q
  corner_agreement : ∀ c d : S.Corner, cut.partition.r c d →
    place c.face ((S.polygon c.face).vertex c.vertex) =
      place d.face ((S.polygon d.face).vertex d.vertex)
  connected : ConnectedSpace cut.Space
  interiors_disjoint : ∀ f g, f ≠ g →
    Disjoint (interior (place f '' (S.polygon f).region))
      (interior (place g '' (S.polygon g).region))

def HasVertexUnfolding (S : PolyhedralSurface) : Prop := Nonempty (VertexUnfolding S)

namespace VertexUnfolding

variable {S : PolyhedralSurface} (U : VertexUnfolding S)

theorem placement_agreement {x y : S.FacePoint} (h : U.cut.Identifies x y) :
    U.place x.1 x.2.val = U.place y.1 y.2.val := by
  cases h with
  | corner c d hcd => exact U.corner_agreement c d hcd
  | edge e he t ht =>
    change U.place e.first (AffineMap.lineMap _ _ t) =
      U.place e.second (AffineMap.lineMap _ _ t)
    rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module,
      euclideanSq_preserving_combo (U.place e.first) (U.rigid e.first)
        (1 - t) t (by ring),
      euclideanSq_preserving_combo (U.place e.second) (U.rigid e.second)
        (1 - t) t (by ring)]
    have hstart := U.corner_agreement e.firstStart e.secondStart (U.cut.endpoints e he).1
    have hfinish := U.corner_agreement e.firstFinish e.secondFinish (U.cut.endpoints e he).2
    simpa only [PolyhedralSurface.CommonEdge.firstStart, PolyhedralSurface.CommonEdge.secondStart,
      PolyhedralSurface.CommonEdge.firstFinish, PolyhedralSurface.CommonEdge.secondFinish] using
      congrArg₂ (fun p q => (1 - t) • p + t • q) hstart hfinish

def planarMap : U.cut.Space → Plane :=
  Quot.lift (fun x : S.FacePoint => U.place x.1 x.2.val)
    (fun _ _ h => U.placement_agreement h)

@[simp] theorem planarMap_faceToCut (f : Fin S.incidence.faces.length)
    (p : (S.polygon f).region) :
    U.planarMap (U.cut.faceToCut f p) = U.place f p.val := rfl

theorem continuous_planarMap : Continuous U.planarMap := by
  apply continuous_quot_lift
  apply continuous_sigma
  intro f
  exact (continuous_of_euclideanRigid (U.place f) (U.rigid f)).comp continuous_subtype_val

theorem range_planarMap : range U.planarMap =
    ⋃ f, U.place f '' (S.polygon f).region := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    refine Quot.inductionOn q ?_
    rintro ⟨f, q⟩
    exact mem_iUnion.mpr ⟨f, q.val, q.property, rfl⟩
  · intro hp
    obtain ⟨f, q, hq, rfl⟩ := mem_iUnion.mp hp
    exact ⟨U.cut.faceToCut f ⟨q, hq⟩, rfl⟩

theorem faceToCut_isEmbedding (f : Fin S.incidence.faces.length) :
    IsEmbedding (U.cut.faceToCut f) := by
  obtain ⟨e, he⟩ := rigidPlaneMap_homeomorph (U.place f) (U.rigid f)
  apply IsEmbedding.of_comp (U.cut.continuous_faceToCut f) U.continuous_planarMap
  have hcomp : U.planarMap ∘ U.cut.faceToCut f =
      (e : Plane → Plane) ∘ Subtype.val := by
    funext p
    exact (he p.val).symm
  rw [hcomp]
  exact e.isEmbedding.comp IsEmbedding.subtypeVal

theorem planar_image_connected : IsConnected (range U.planarMap) := by
  letI := U.connected
  exact isConnected_range U.continuous_planarMap

theorem retained_corners_connect_faces :
    ∀ f g, Relation.ReflTransGen U.cut.Adjacent f g := by
  letI := U.connected
  exact U.cut.faces_connected_of_connectedSpace

end VertexUnfolding

end Ununfoldability.Vertex

end
