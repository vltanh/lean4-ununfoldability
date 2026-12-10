module

public import Ununfoldability.Vertex.VertexCopies
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Algebra.Group.ContinuousDiv

@[expose] public section

noncomputable section

/-!
# Cutting original edges and retaining the prescribed vertex hinges

The carrier before gluing is the disjoint union of *all points* of the intact
original face regions. The only generating identifications join the exit
vertex of one trail face to the entry vertex of its successor. This is the
usual point-hinged interpretation of a vertex unfolding: original edges are
cut, whole faces are retained, and selected original vertex copies remain
attached. The noncrossing condition comes from the original vertex rotations.

The quotient is connected because its original face images form a chain,
not because unrelated boundary points happen to coincide in the plane.
Positive support width makes the hinge identifications a matching. Thus
each quotient class has at most two face points; no face interior or edge
interior is identified to a different face. Actual rigid homeomorphisms of
the plane descend to a continuous quotient map and prove that every intact
face embeds in the cut space with its original topology.

The statements apply in particular when the input face regions are simple
polygonal disks on an embedded sphere. Their geometric validity, the
correspondence of their actual vertex links with a supplied rotation system,
and exhaustive incidence coverage are not assumptions hidden in this
quotient construction. This source is an uncompiled draft.
-/

namespace Ununfoldability.Vertex

open Set Topology

/-- Each actual strip placement is a homeomorphism, as well as preserving
squared Euclidean distances. The expression is exactly the previous strip
map, with translations composed with its rotation. -/
def stripPlacementHomeomorph (faces : ℕ → WeakSupportFace) (k : ℕ) : Plane ≃ₜ Plane :=
  (Homeomorph.subRight (faces k).entry).trans
    ((faces k).direction.rotation.trans (Homeomorph.addRight (stripAnchor faces k)))

@[simp] theorem stripPlacementHomeomorph_apply
    (faces : ℕ → WeakSupportFace) (k : ℕ) (p : Plane) :
    stripPlacementHomeomorph faces k p = stripPlacement faces k p := rfl

/-- The support strip construction with its genuine plane homeomorphisms
retained in the output. This adds topology to the previous metric statement. -/
theorem exists_finite_support_strip_homeomorphs {n : ℕ}
    (faces : Fin n → WeakSupportFace) :
    ∃ place : Fin n → Plane ≃ₜ Plane,
      (∀ i p q, euclideanSq (place i p) (place i q) = euclideanSq p q) ∧
      (∀ i j, i.val + 1 = j.val →
        place i (faces i).exit = place j (faces j).entry) ∧
      (∀ i j, i ≠ j → Disjoint
        (interior (place i '' (faces i).region))
        (interior (place j '' (faces j).region))) := by
  cases n with
  | zero =>
    refine ⟨fun i => Fin.elim0 i, ?_, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
  | succ n =>
    let extended : ℕ → WeakSupportFace := fun k =>
      if h : k < n + 1 then faces ⟨k, h⟩ else faces 0
    have hext (i : Fin (n + 1)) : extended i.val = faces i := by
      simp only [extended, dite_eq_left i.isLt]
    have hregion (i : Fin (n + 1)) : stripRegion extended i.val =
        stripPlacement extended i.val '' (faces i).region := by
      change stripPlacement extended i.val '' (extended i.val).region = _
      rw [hext i]
    refine ⟨fun i => stripPlacementHomeomorph extended i.val, ?_, ?_, ?_⟩
    · intro i p q
      exact stripPlacement_rigid extended i.val p q
    · intro i j hij
      change stripPlacement extended i.val (faces i).exit =
        stripPlacement extended j.val (faces j).entry
      rw [← hext i, ← hext j]
      simpa only [hij] using stripPlacement_hinge extended i.val
    · intro i j hij
      have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
      change Disjoint
        (interior (stripPlacement extended i.val '' (faces i).region))
        (interior (stripPlacement extended j.val '' (faces j).region))
      simpa only [hregion i, hregion j] using
        stripRegion_interiors_disjoint extended hval

namespace Minima

theorem supportTrail_homeomorphic_placement
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (geom : FaceGeometry g)
    (hm : ModelsGeometricallySupported geom table a) :
    ∃ place : Fin t.length → Plane ≃ₜ Plane,
      IsRigidTrailPlacement ht geom (fun i => place i) := by
  obtain ⟨place, hr, hh, hd⟩ :=
    exists_finite_support_strip_homeomorphs (trailSupportFace ht geom hm)
  refine ⟨place, hr, ?_, ?_⟩
  · intro i j hij
    exact ⟨consecutive_get ht.2.2.2 i j hij, by simpa using hh i j hij⟩
  · intro i j hij
    simpa only [trailSupportFace_region] using hd i j hij

/-- An arbitrary point of an intact original face, with faces indexed in
the checked trail order. This includes all interior and boundary points. -/
abbrev TrailFacePoint {g : Incidence} {table : List (List Model)}
    {a : Assignment} {t : Trail} (ht : IsSupportTrail g table a t)
    (geom : FaceGeometry g) :=
  Σ i : Fin t.length, geom.region (trailFace ht i)

theorem TrailFacePoint.ext {g : Incidence} {table : List (List Model)}
    {a : Assignment} {t : Trail} {ht : IsSupportTrail g table a t}
    {geom : FaceGeometry g} {x y : TrailFacePoint ht geom}
    (hi : x.1 = y.1) (hp : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨i, x⟩
  rcases y with ⟨j, y⟩
  dsimp at hi hp
  cases hi
  have heq : x = y := Subtype.ext hp
  cases heq
  rfl

/-- The generating identification at a prescribed original vertex. No
geometric coincidence other than these listed hinges generates a relation. -/
def FacePointHinge {g : Incidence} {table : List (List Model)}
    {a : Assignment} {t : Trail} (ht : IsSupportTrail g table a t)
    (geom : FaceGeometry g) (x y : TrailFacePoint ht geom) : Prop :=
  x.1.val + 1 = y.1.val ∧
  x.2.val = geom.vertex (trailFace ht x.1) (t.get x.1).exit ∧
  y.2.val = geom.vertex (trailFace ht y.1) (t.get y.1).entry

/-- The face space after cutting the original edges and retaining only
the prescribed point hinges. Its topology is the usual quotient topology. -/
abbrev VertexCutSpace {g : Incidence} {table : List (List Model)}
    {a : Assignment} {t : Trail} (ht : IsSupportTrail g table a t)
    (geom : FaceGeometry g) := Quot (FacePointHinge ht geom)

def cutPoint {g : Incidence} {table : List (List Model)}
    {a : Assignment} {t : Trail} (ht : IsSupportTrail g table a t)
    (geom : FaceGeometry g) (x : TrailFacePoint ht geom) : VertexCutSpace ht geom :=
  Quot.mk (FacePointHinge ht geom) x

/-- The canonical inclusion of an entire original face into the cut space. -/
def faceToCut {g : Incidence} {table : List (List Model)}
    {a : Assignment} {t : Trail} (ht : IsSupportTrail g table a t)
    (geom : FaceGeometry g) (i : Fin t.length) :
    geom.region (trailFace ht i) → VertexCutSpace ht geom :=
  fun p => cutPoint ht geom ⟨i, p⟩

theorem continuous_cutPoint {g : Incidence} {table : List (List Model)}
    {a : Assignment} {t : Trail} (ht : IsSupportTrail g table a t)
    (geom : FaceGeometry g) : Continuous (cutPoint ht geom) :=
  continuous_quot_mk

theorem continuous_faceToCut {g : Incidence} {table : List (List Model)}
    {a : Assignment} {t : Trail} (ht : IsSupportTrail g table a t)
    (geom : FaceGeometry g) (i : Fin t.length) : Continuous (faceToCut ht geom i) :=
  (continuous_cutPoint ht geom).comp continuous_sigmaMk

/-- Positive support width separates the actual two ports of a face, even
when the supporting functionals are weak and other boundary contacts occur. -/
theorem trail_geometric_ports_ne {g : Incidence} {table : List (List Model)}
    {a : Assignment} {t : Trail} (ht : IsSupportTrail g table a t)
    (geom : FaceGeometry g) (hm : ModelsGeometricallySupported geom table a)
    (i : Fin t.length) :
    geom.vertex (trailFace ht i) (t.get i).entry ≠
      geom.vertex (trailFace ht i) (t.get i).exit := by
  intro heq
  have hp := (trailSupportFace ht geom hm i).positive_width
  rw [trailSupportFace_entry, trailSupportFace_exit, heq] at hp
  exact (lt_irrefl _) hp

theorem FacePointHinge.target_unique
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    {ht : IsSupportTrail g table a t} {geom : FaceGeometry g}
    {x y z : TrailFacePoint ht geom}
    (hy : FacePointHinge ht geom x y) (hz : FacePointHinge ht geom x z) : y = z := by
  have hi : y.1 = z.1 := Fin.ext (hy.1.symm.trans hz.1)
  apply TrailFacePoint.ext hi
  rw [hy.2.2, hz.2.2, hi]

theorem FacePointHinge.source_unique
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    {ht : IsSupportTrail g table a t} {geom : FaceGeometry g}
    {x y z : TrailFacePoint ht geom}
    (hy : FacePointHinge ht geom y x) (hz : FacePointHinge ht geom z x) : y = z := by
  have hi : y.1 = z.1 := by
    apply Fin.ext
    have h1 := hy.1
    have h2 := hz.1
    omega
  apply TrailFacePoint.ext hi
  rw [hy.2.1, hz.2.1, hi]

theorem FacePointHinge.not_successive
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    {ht : IsSupportTrail g table a t} {geom : FaceGeometry g}
    (hm : ModelsGeometricallySupported geom table a)
    {x y z : TrailFacePoint ht geom}
    (hxy : FacePointHinge ht geom x y) (hyz : FacePointHinge ht geom y z) : False :=
  trail_geometric_ports_ne ht geom hm y.1 (hxy.2.2.symm.trans hyz.2.1)

def SameCutPoint {g : Incidence} {table : List (List Model)}
    {a : Assignment} {t : Trail} (ht : IsSupportTrail g table a t)
    (geom : FaceGeometry g) (x y : TrailFacePoint ht geom) : Prop :=
  x = y ∨ FacePointHinge ht geom x y ∨ FacePointHinge ht geom y x

theorem sameCutPoint_equivalence
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (geom : FaceGeometry g)
    (hm : ModelsGeometricallySupported geom table a) :
    Equivalence (SameCutPoint ht geom) := by
  refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
  · intro x y h
    rcases h with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · intro x y z hxy hyz
    rcases hxy with rfl | hxy | hyx
    · exact hyz
    · rcases hyz with rfl | hyz | hzy
      · exact Or.inr (Or.inl hxy)
      · exact False.elim (FacePointHinge.not_successive hm hxy hyz)
      · exact Or.inl (FacePointHinge.source_unique hxy hzy)
    · rcases hyz with rfl | hyz | hzy
      · exact Or.inr (Or.inr hyx)
      · exact Or.inl (FacePointHinge.target_unique hyx hyz)
      · exact False.elim (FacePointHinge.not_successive hm hzy hyx)

/-- The equivalence closure makes no additional identifications. In
particular, all non-port face points are retained as singleton classes. -/
theorem cutPoint_eq_iff
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (geom : FaceGeometry g)
    (hm : ModelsGeometricallySupported geom table a) (x y : TrailFacePoint ht geom) :
    cutPoint ht geom x = cutPoint ht geom y ↔ SameCutPoint ht geom x y := by
  constructor
  · intro h
    have hg := Quot.eqvGen_exact (r := FacePointHinge ht geom) h
    clear h
    have heq := sameCutPoint_equivalence ht geom hm
    induction hg with
    | rel x y h => exact Or.inr (Or.inl h)
    | refl x => exact heq.refl x
    | symm x y _ ih => exact heq.symm ih
    | trans x y z _ _ ih₁ ih₂ => exact heq.trans ih₁ ih₂
  · rintro (h | h | h)
    · exact congrArg (cutPoint ht geom) h
    · exact Quot.sound h
    · exact (Quot.sound h).symm

theorem vertexCutSpace_class_at_most_two
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (geom : FaceGeometry g)
    (hm : ModelsGeometricallySupported geom table a) {x y z : TrailFacePoint ht geom}
    (hxy : cutPoint ht geom x = cutPoint ht geom y)
    (hxz : cutPoint ht geom x = cutPoint ht geom z) : x = y ∨ x = z ∨ y = z := by
  rcases (cutPoint_eq_iff ht geom hm x y).mp hxy with h | hxy | hyx
  · exact Or.inl h
  · rcases (cutPoint_eq_iff ht geom hm x z).mp hxz with h | hxz | hzx
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (FacePointHinge.target_unique hxy hxz))
    · exact False.elim (FacePointHinge.not_successive hm hzx hxy)
  · rcases (cutPoint_eq_iff ht geom hm x z).mp hxz with h | hxz | hzx
    · exact Or.inr (Or.inl h)
    · exact False.elim (FacePointHinge.not_successive hm hyx hxz)
    · exact Or.inr (Or.inr (FacePointHinge.source_unique hyx hzx))

/-- Every face stays intact as a set: no two of its distinct points are
identified, including boundary points and concave corners. -/
theorem faceToCut_injective
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (geom : FaceGeometry g)
    (hm : ModelsGeometricallySupported geom table a) (i : Fin t.length) :
    Function.Injective (faceToCut ht geom i) := by
  intro p q hpq
  rcases (cutPoint_eq_iff ht geom hm ⟨i, p⟩ ⟨i, q⟩).1 hpq with h | h | h
  · apply Subtype.ext
    exact congrArg (fun x : TrailFacePoint ht geom => x.2.val) h
  · have hi := h.1
    change i.val + 1 = i.val at hi
    omega
  · have hi := h.1
    change i.val + 1 = i.val at hi
    omega

/-- A point other than the two chosen original vertices is not identified
to any other face point. Thus all edge interiors and face interiors remain
cut apart whenever the original vertex points lie on the face boundary. -/
theorem cutPoint_eq_of_not_port
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (geom : FaceGeometry g)
    (hm : ModelsGeometricallySupported geom table a) {x y : TrailFacePoint ht geom}
    (hin : x.2.val ≠ geom.vertex (trailFace ht x.1) (t.get x.1).entry)
    (hout : x.2.val ≠ geom.vertex (trailFace ht x.1) (t.get x.1).exit)
    (h : cutPoint ht geom x = cutPoint ht geom y) : x = y := by
  rcases (cutPoint_eq_iff ht geom hm x y).1 h with h | h | h
  · exact h
  · exact False.elim (hout h.2.1)
  · exact False.elim (hin h.2.2)

/-- An original labeled corner, regarded as a point of its intact face. -/
def cornerFacePoint {g : Incidence} {table : List (List Model)}
    {a : Assignment} {t : Trail} (ht : IsSupportTrail g table a t)
    (geom : FaceGeometry g) (c : TrailCorner g t) : TrailFacePoint ht geom :=
  ⟨c.position, geom.vertex (trailFace ht c.position) c.vertex,
    geom.vertex_mem (trailFace ht c.position) c.vertex c.on_face⟩

theorem FacePointHinge.of_cornerHinge
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (geom : FaceGeometry g)
    {c d : TrailCorner g t} (h : CornerHinge c d) :
    FacePointHinge ht geom (cornerFacePoint ht geom c) (cornerFacePoint ht geom d) := by
  refine ⟨h.1, ?_, ?_⟩
  · exact congrArg (geom.vertex (trailFace ht c.position)) h.2.1
  · exact congrArg (geom.vertex (trailFace ht d.position)) h.2.2

/-- Every generating whole-face identification comes from two occurrences
of the same original labeled vertex. -/
theorem FacePointHinge.exists_corners
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (geom : FaceGeometry g)
    {x y : TrailFacePoint ht geom} (h : FacePointHinge ht geom x y) :
    ∃ c d : TrailCorner g t, CornerHinge c d ∧
      cornerFacePoint ht geom c = x ∧ cornerFacePoint ht geom d = y ∧
      c.vertex = d.vertex := by
  let c := exitCorner ht x.1
  let d := entryCorner ht y.1
  have hh : CornerHinge c d := exitCorner_entryCorner_hinge ht x.1 y.1 h.1
  refine ⟨c, d, hh, ?_, ?_, CornerHinge.vertex_eq ht hh⟩
  · exact TrailFacePoint.ext (by rfl) h.2.1.symm
  · exact TrailFacePoint.ext (by rfl) h.2.2.symm

theorem cornerFacePoint_injective
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (geom : FaceGeometry g)
    (hinj : ∀ f : Fin g.faces.length, Set.InjOn (geom.vertex f)
      ((g.faces.getD f.val []).toFinset : Set Nat)) :
    Function.Injective (cornerFacePoint ht geom) := by
  rintro ⟨i, u, hu⟩ ⟨j, v, hv⟩ heq
  have hij : i = j := congrArg (fun x : TrailFacePoint ht geom => x.1) heq
  cases hij
  refine TrailCorner.ext (by rfl) ?_
  apply hinj (trailFace ht i) (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr hv)
  exact congrArg (fun x : TrailFacePoint ht geom => x.2.val) heq

/-- With distinct original corner coordinates, the whole-face generating
relation and the labeled corner generating relation agree exactly. -/
theorem facePointHinge_corners_iff
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (geom : FaceGeometry g)
    (hinj : ∀ f : Fin g.faces.length, Set.InjOn (geom.vertex f)
      ((g.faces.getD f.val []).toFinset : Set Nat)) (c d : TrailCorner g t) :
    FacePointHinge ht geom (cornerFacePoint ht geom c) (cornerFacePoint ht geom d) ↔
      CornerHinge c d := by
  constructor
  · intro h
    refine ⟨h.1, ?_, ?_⟩
    · exact hinj (trailFace ht c.position) (List.mem_toFinset.mpr c.on_face)
        (List.mem_toFinset.mpr
          (ht.2.2.1 (t.get c.position) (List.get_mem t c.position)).2.2.2.1) h.2.1
    · exact hinj (trailFace ht d.position) (List.mem_toFinset.mpr d.on_face)
        (List.mem_toFinset.mpr
          (ht.2.2.1 (t.get d.position) (List.get_mem t d.position)).2.2.1) h.2.2
  · exact FacePointHinge.of_cornerHinge ht geom

/-- The finite quotient of original corners is exactly the restriction of
the whole-face quotient to those corners. -/
theorem cutPoint_corners_eq_iff
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (geom : FaceGeometry g)
    (hm : ModelsGeometricallySupported geom table a)
    (hinj : ∀ f : Fin g.faces.length, Set.InjOn (geom.vertex f)
      ((g.faces.getD f.val []).toFinset : Set Nat)) (c d : TrailCorner g t) :
    cutPoint ht geom (cornerFacePoint ht geom c) =
        cutPoint ht geom (cornerFacePoint ht geom d) ↔
      cornerCopy ht c = cornerCopy ht d := by
  rw [cutPoint_eq_iff ht geom hm, cornerCopy_eq_iff]
  change (cornerFacePoint ht geom c = cornerFacePoint ht geom d ∨
      FacePointHinge ht geom (cornerFacePoint ht geom c) (cornerFacePoint ht geom d) ∨
      FacePointHinge ht geom (cornerFacePoint ht geom d) (cornerFacePoint ht geom c)) ↔ _
  rw [facePointHinge_corners_iff ht geom hinj c d,
    facePointHinge_corners_iff ht geom hinj d c]
  exact or_congr (cornerFacePoint_injective ht geom hinj).eq_iff Iff.rfl

/-- The existing finite vertex-copy type embeds into the actual cut space. -/
def VertexCopy.toCutSpace
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (geom : FaceGeometry g) :
    VertexCopy ht → VertexCutSpace ht geom :=
  Quotient.lift (fun c => cutPoint ht geom (cornerFacePoint ht geom c)) (by
    intro c d h
    rcases h with rfl | h | h
    · rfl
    · exact Quot.sound (FacePointHinge.of_cornerHinge ht geom h)
    · exact (Quot.sound (FacePointHinge.of_cornerHinge ht geom h)).symm)

@[simp] theorem VertexCopy.toCutSpace_cornerCopy
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (geom : FaceGeometry g) (c : TrailCorner g t) :
    VertexCopy.toCutSpace ht geom (cornerCopy ht c) =
      cutPoint ht geom (cornerFacePoint ht geom c) := rfl

theorem VertexCopy.toCutSpace_injective
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (geom : FaceGeometry g)
    (hm : ModelsGeometricallySupported geom table a)
    (hinj : ∀ f : Fin g.faces.length, Set.InjOn (geom.vertex f)
      ((g.faces.getD f.val []).toFinset : Set Nat)) :
    Function.Injective (VertexCopy.toCutSpace ht geom) := by
  intro q r
  refine Quotient.inductionOn₂ q r ?_
  intro c d h
  exact (cutPoint_corners_eq_iff ht geom hm hinj c d).mp h

/-- The original checked cyclic links control the actual corner classes in
the whole-face quotient. No new gluing is introduced by taking that quotient. -/
theorem wholeFace_corner_classes_noninterlacing
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    {rotations : VertexRotations}
    (h : IsNoncrossingSupportTrail g table a rotations t) (geom : FaceGeometry g)
    (hm : ModelsGeometricallySupported geom table a)
    (hinj : ∀ f : Fin g.faces.length, Set.InjOn (geom.vertex f)
      ((g.faces.getD f.val []).toFinset : Set Nat))
    {c d e f : TrailCorner g t} (hv : c.vertex < g.vertices)
    (he : e.vertex = c.vertex) (hcd : c ≠ d) (hef : e ≠ f)
    (hc : cutPoint h.1 geom (cornerFacePoint h.1 geom c) =
      cutPoint h.1 geom (cornerFacePoint h.1 geom d))
    (hf : cutPoint h.1 geom (cornerFacePoint h.1 geom e) =
      cutPoint h.1 geom (cornerFacePoint h.1 geom f)) :
    ¬ChordsInterlace (rotations.getD c.vertex []) (cornerChord c d) (cornerChord e f) :=
  vertexCopy_classes_noninterlacing h hv he hcd hef
    ((cutPoint_corners_eq_iff h.1 geom hm hinj c d).mp hc)
    ((cutPoint_corners_eq_iff h.1 geom hm hinj e f).mp hf)

/-- No nonvertex point participates in a retained hinge. In a valid simple
polygon this applies to every face-interior point and every edge-interior
point, independently of accidental planar contacts after placement. -/
theorem cutPoint_eq_of_not_original_vertex
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (geom : FaceGeometry g)
    (hm : ModelsGeometricallySupported geom table a) {x y : TrailFacePoint ht geom}
    (hvertex : ∀ v ∈ g.faces.getD (t.get x.1).face [],
      x.2.val ≠ geom.vertex (trailFace ht x.1) v)
    (h : cutPoint ht geom x = cutPoint ht geom y) : x = y := by
  apply cutPoint_eq_of_not_port ht geom hm
    (hvertex _ (ht.2.2.1 (t.get x.1) (List.get_mem t x.1)).2.2.1)
    (hvertex _ (ht.2.2.1 (t.get x.1) (List.get_mem t x.1)).2.2.2.1) h

/-- In an actual polygon the original vertices lie on its boundary. Under
that concrete geometric fact, a face-interior point is a singleton class
and is never identified to any point of another original face. -/
theorem cutPoint_eq_of_interior
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (geom : FaceGeometry g)
    (hm : ModelsGeometricallySupported geom table a)
    (hboundary : ∀ f : Fin g.faces.length, ∀ v ∈ g.faces.getD f.val [],
      geom.vertex f v ∉ interior (geom.region f))
    {x y : TrailFacePoint ht geom}
    (hx : x.2.val ∈ interior (geom.region (trailFace ht x.1)))
    (h : cutPoint ht geom x = cutPoint ht geom y) : x = y := by
  apply cutPoint_eq_of_not_original_vertex ht geom hm ?_ h
  intro v hv heq
  apply hboundary (trailFace ht x.1) v hv
  simpa only [heq] using hx

/-- Adjacent intact face images meet at their designated original hinge
in the quotient itself, before any planar placement is chosen. -/
theorem faceToCut_consecutive_intersection
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (geom : FaceGeometry g)
    (i j : Fin t.length) (hij : i.val + 1 = j.val) :
    (Set.range (faceToCut ht geom i) ∩ Set.range (faceToCut ht geom j)).Nonempty := by
  let c := cornerFacePoint ht geom (exitCorner ht i)
  let d := cornerFacePoint ht geom (entryCorner ht j)
  have hh : FacePointHinge ht geom c d :=
    FacePointHinge.of_cornerHinge ht geom (exitCorner_entryCorner_hinge ht i j hij)
  refine ⟨cutPoint ht geom c, ⟨c.2, rfl⟩, ⟨d.2, ?_⟩⟩
  exact (Quot.sound hh).symm

/-- All points of the cut space belong to an intact original face. -/
theorem iUnion_range_faceToCut
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (geom : FaceGeometry g) :
    (⋃ i, Set.range (faceToCut ht geom i)) = (Set.univ : Set (VertexCutSpace ht geom)) := by
  ext q
  constructor
  · intro _
    trivial
  · intro _
    refine Quot.inductionOn q ?_
    rintro ⟨i, p⟩
    exact Set.mem_iUnion.mpr ⟨i, p, rfl⟩

/-- The actual cut space is connected through its retained hinges. This
does not infer source connectivity from accidental contacts in its image. -/
theorem vertexCutSpace_connected
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (geom : FaceGeometry g)
    (hn : 0 < g.faces.length) (hc : ∀ f, IsConnected (geom.region f)) :
    ConnectedSpace (VertexCutSpace ht geom) := by
  have hpositive : 0 < t.length := by simpa only [ht.1] using hn
  let s : ℕ → Set (VertexCutSpace ht geom) := fun k =>
    if hk : k < t.length then Set.range (faceToCut ht geom ⟨k, hk⟩) else ∅
  have hs (k : ℕ) (hk : k < t.length) :
      s k = Set.range (faceToCut ht geom ⟨k, hk⟩) := by
    simp only [s, dif_pos hk]
  have hchain : IsConnected (⋃ k ∈ Set.Iio t.length, s k) := by
    apply IsConnected.biUnion_of_chain ⟨0, hpositive⟩ Set.ordConnected_Iio
    · intro k hk
      rw [hs k hk]
      letI : ConnectedSpace (geom.region (trailFace ht ⟨k, hk⟩)) :=
        isConnected_iff_connectedSpace.mp (hc (trailFace ht ⟨k, hk⟩))
      exact isConnected_range (continuous_faceToCut ht geom ⟨k, hk⟩)
    · intro k hk hk'
      change k + 1 < t.length at hk'
      change (s k ∩ s (k + 1)).Nonempty
      rw [hs k hk, hs (k + 1) hk']
      exact faceToCut_consecutive_intersection ht geom ⟨k, hk⟩ ⟨k + 1, hk'⟩ rfl
  have hcover : (⋃ k ∈ Set.Iio t.length, s k) =
      (Set.univ : Set (VertexCutSpace ht geom)) := by
    ext q
    constructor
    · intro _
      trivial
    · intro _
      refine Quot.inductionOn q ?_
      rintro ⟨i, p⟩
      apply Set.mem_iUnion₂.mpr
      refine ⟨i.val, i.isLt, ?_⟩
      rw [hs i.val i.isLt]
      exact ⟨p, rfl⟩
  exact connectedSpace_iff_univ.mpr (hcover ▸ hchain)

/-- The maps of the intact faces agree at every generating hinge. -/
theorem facePoint_placement_eq_of_hinge
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    {ht : IsSupportTrail g table a t} {geom : FaceGeometry g}
    {place : Fin t.length → Plane → Plane} (hp : IsRigidTrailPlacement ht geom place)
    {x y : TrailFacePoint ht geom} (h : FacePointHinge ht geom x y) :
    place x.1 x.2.val = place y.1 y.2.val := by
  rw [h.2.1, h.2.2]
  exact (hp.2.1 x.1 y.1 h.1).2

/-- The planar map of the whole cut face space. Unrelated boundary contacts
remain distinct points in its source. -/
def VertexCutSpace.planarMap
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (geom : FaceGeometry g)
    {place : Fin t.length → Plane → Plane} (hp : IsRigidTrailPlacement ht geom place) :
    VertexCutSpace ht geom → Plane :=
  Quot.lift (fun x : TrailFacePoint ht geom => place x.1 x.2.val)
    (fun _ _ h => facePoint_placement_eq_of_hinge hp h)

@[simp] theorem VertexCutSpace.planarMap_faceToCut
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (geom : FaceGeometry g)
    {place : Fin t.length → Plane → Plane} (hp : IsRigidTrailPlacement ht geom place)
    (i : Fin t.length) (p : geom.region (trailFace ht i)) :
    VertexCutSpace.planarMap ht geom hp (faceToCut ht geom i p) = place i p.val := rfl

theorem VertexCutSpace.continuous_planarMap
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (geom : FaceGeometry g)
    {place : Fin t.length → Plane → Plane} (hp : IsRigidTrailPlacement ht geom place)
    (hcontinuous : ∀ i, Continuous (place i)) :
    Continuous (VertexCutSpace.planarMap ht geom hp) := by
  apply continuous_quot_lift
  apply continuous_sigma
  intro i
  exact (hcontinuous i).comp continuous_subtype_val

/-- The planar image is exactly the union of the images of the intact
original faces. There are no added connecting segments or missing regions. -/
theorem VertexCutSpace.range_planarMap
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (geom : FaceGeometry g)
    {place : Fin t.length → Plane → Plane} (hp : IsRigidTrailPlacement ht geom place) :
    Set.range (VertexCutSpace.planarMap ht geom hp) =
      ⋃ i, place i '' geom.region (trailFace ht i) := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    refine Quot.inductionOn q ?_
    rintro ⟨i, p⟩
    exact Set.mem_iUnion.mpr ⟨i, p.val, p.property, rfl⟩
  · intro hp'
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp'
    obtain ⟨x, hx, rfl⟩ := hi
    exact ⟨faceToCut ht geom i ⟨x, hx⟩, rfl⟩

/-- If the actual face maps are homeomorphisms of the plane, their maps
into the quotient are topological embeddings. Thus any simple polygonal
disk retains its full original topology in the cut space. -/
theorem faceToCut_isEmbedding_of_homeomorphs
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (geom : FaceGeometry g)
    (place : Fin t.length → Plane ≃ₜ Plane)
    (hp : IsRigidTrailPlacement ht geom (fun i => place i)) (i : Fin t.length) :
    IsEmbedding (faceToCut ht geom i) := by
  apply IsEmbedding.of_comp (continuous_faceToCut ht geom i)
    (VertexCutSpace.continuous_planarMap ht geom hp (fun j => (place j).continuous))
  simpa only [Function.comp_def, VertexCutSpace.planarMap_faceToCut] using
    (place i).isEmbedding.comp IsEmbedding.subtypeVal

/-- A consistent original spatial chart descends to the cut space. This
map records exactly which points of the original surface were separated
by cutting: all face points retain their original spatial locations. -/
def VertexCutSpace.originalMap
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (geom : FaceGeometry g)
    {X : Type*} (point : Nat → X) (chart : Fin g.faces.length → Plane → X)
    (hchart : ∀ f v, v ∈ g.faces.getD f.val [] →
      chart f (geom.vertex f v) = point v) : VertexCutSpace ht geom → X :=
  Quot.lift (fun x : TrailFacePoint ht geom => chart (trailFace ht x.1) x.2.val) (by
    intro x y h
    rw [h.2.1, h.2.2]
    rw [hchart (trailFace ht x.1) (t.get x.1).exit
        (ht.2.2.1 (t.get x.1) (List.get_mem t x.1)).2.2.2.1,
      hchart (trailFace ht y.1) (t.get y.1).entry
        (ht.2.2.1 (t.get y.1) (List.get_mem t y.1)).2.2.1]
    exact congrArg point (consecutive_get ht.2.2.2 x.1 y.1 h.1))

@[simp] theorem VertexCutSpace.originalMap_faceToCut
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (geom : FaceGeometry g)
    {X : Type*} (point : Nat → X) (chart : Fin g.faces.length → Plane → X)
    (hchart : ∀ f v, v ∈ g.faces.getD f.val [] →
      chart f (geom.vertex f v) = point v)
    (i : Fin t.length) (p : geom.region (trailFace ht i)) :
    VertexCutSpace.originalMap ht geom point chart hchart (faceToCut ht geom i p) =
      chart (trailFace ht i) p.val := rfl

theorem VertexCutSpace.continuous_originalMap
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (geom : FaceGeometry g)
    {X : Type*} [TopologicalSpace X]
    (point : Nat → X) (chart : Fin g.faces.length → Plane → X)
    (hchart : ∀ f v, v ∈ g.faces.getD f.val [] →
      chart f (geom.vertex f v) = point v)
    (hcontinuous : ∀ f, Continuous (chart f)) :
    Continuous (VertexCutSpace.originalMap ht geom point chart hchart) := by
  apply continuous_quot_lift
  apply continuous_sigma
  intro i
  exact (hcontinuous (trailFace ht i)).comp continuous_subtype_val

/-- The actual whole-face quotient's retained original corner classes do
not alternate in the supplied original cyclic vertex links. -/
def WholeFaceCornersNoninterlacing
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    (ht : IsSupportTrail g table a t) (geom : FaceGeometry g)
    (rotations : VertexRotations) : Prop :=
  ∀ c d e f : TrailCorner g t, e.vertex = c.vertex →
    c ≠ d → e ≠ f →
    cutPoint ht geom (cornerFacePoint ht geom c) =
      cutPoint ht geom (cornerFacePoint ht geom d) →
    cutPoint ht geom (cornerFacePoint ht geom e) =
      cutPoint ht geom (cornerFacePoint ht geom f) →
    ¬ChordsInterlace (rotations.getD c.vertex []) (cornerChord c d) (cornerChord e f)

/-- A checked noncrossing support trail yields a connected point-hinged
space of the actual intact faces and a continuous nonoverlapping rigid
planar realization of that space. Each face embeds with its original
topology; its points have exactly their prescribed rigid planar locations.
The retained corner connections respect the original checked cyclic links.

For simple polygonal disk inputs with those actual links, this is a vertex
unfolding obtained by cutting the original edges and splitting vertices.
No surface points are removed, no face-interior cut is introduced, and no
accidental planar contact is counted as a retained hinge. -/
theorem supportTrail_wholeFace_vertex_unfolding
    {g : Incidence} {table : List (List Model)} {a : Assignment} {t : Trail}
    {rotations : VertexRotations}
    (h : IsNoncrossingSupportTrail g table a rotations t) (geom : FaceGeometry g)
    (hm : ModelsGeometricallySupported geom table a)
    (hn : 0 < g.faces.length) (hc : ∀ f, IsConnected (geom.region f))
    (hbounded : ∀ f : Fin g.faces.length, ∀ v ∈ g.faces.getD f.val [], v < g.vertices)
    (hinj : ∀ f : Fin g.faces.length, Set.InjOn (geom.vertex f)
      ((g.faces.getD f.val []).toFinset : Set Nat)) :
    ∃ (place : Fin t.length → Plane ≃ₜ Plane)
      (hp : IsRigidTrailPlacement h.1 geom (fun i => place i)),
      ConnectedSpace (VertexCutSpace h.1 geom) ∧
      Continuous (VertexCutSpace.planarMap h.1 geom hp) ∧
      (∀ i, IsEmbedding (faceToCut h.1 geom i)) ∧
      IsConnected (Set.range (VertexCutSpace.planarMap h.1 geom hp)) ∧
      WholeFaceCornersNoninterlacing h.1 geom rotations := by
  obtain ⟨place, hp⟩ := supportTrail_homeomorphic_placement h.1 geom hm
  letI : ConnectedSpace (VertexCutSpace h.1 geom) :=
    vertexCutSpace_connected h.1 geom hn hc
  have hcontinuous := VertexCutSpace.continuous_planarMap h.1 geom hp
    (fun i => (place i).continuous)
  refine ⟨place, hp, inferInstance, hcontinuous,
    fun i => faceToCut_isEmbedding_of_homeomorphs h.1 geom place hp i,
    isConnected_range hcontinuous, ?_⟩
  intro c d e f he hcd hef hc' hf'
  have hv : c.vertex < g.vertices := hbounded (trailFace h.1 c.position) c.vertex c.on_face
  exact wholeFace_corner_classes_noninterlacing h geom hm hinj hv he hcd hef hc' hf'

end Minima
end Ununfoldability.Vertex

end
