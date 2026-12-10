module

public import Ununfoldability.Vertex.SupportStrip
public import Ununfoldability.Vertex.Minima.Certificate
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Chain

@[expose] public section

noncomputable section

/-!
# From a checked support trail to intact geometric face placements

The finite certificate stores original face and vertex labels. This module
proves that a checked trail orders each original face exactly once, preserves
the labels of consecutive hinges, and yields actual rigid planar placements
when its selected pairs have geometric weak-support witnesses.

The conclusion is a planar placement theorem with disjoint actual interiors.
It does not assume or assert a noncrossing realization of the trail's local
connections on the original surface; that separate topological obligation is
not hidden in the input or the conclusion.
-/

namespace Ununfoldability.Vertex.Minima

theorem consecutive_isChain (t : Trail) :
    consecutive t = true ↔ t.IsChain (fun s u => s.exit = u.entry) := by
  induction t with
  | nil => simp [consecutive]
  | cons s t ih =>
    cases t with
    | nil => simp [consecutive]
    | cons u t => simp [consecutive, List.isChain_cons_cons] at ih ⊢
                  exact fun _ => ih

theorem consecutive_get {t : Trail} (ht : consecutive t = true)
    (i j : Fin t.length) (hij : i.val + 1 = j.val) :
    (t.get i).exit = (t.get j).entry := by
  have hchain := (consecutive_isChain t).1 ht
  have hnext : i.val + 1 < t.length := by omega
  have hs := (List.isChain_iff_getElem.1 hchain) i.val hnext
  simpa only [List.get_eq_getElem, hij] using hs

/-- The original face label at a trail position, with its checked bound. -/
def trailFace {g : Incidence} {table : List (List Model)}
    {a : Assignment} {t : Trail} (ht : IsSupportTrail g table a t)
    (i : Fin t.length) : Fin g.faces.length :=
  ⟨(t.get i).face, (ht.2.2.1 (t.get i) (List.get_mem t i)).1⟩

@[simp] theorem trailFace_val {g : Incidence} {table : List (List Model)}
    {a : Assignment} {t : Trail} (ht : IsSupportTrail g table a t)
    (i : Fin t.length) : (trailFace ht i).val = (t.get i).face := rfl

theorem trailFace_surjective {g : Incidence} {table : List (List Model)}
    {a : Assignment} {t : Trail} (ht : IsSupportTrail g table a t) :
    Function.Surjective (trailFace ht) := by
  intro f
  have hc := ht.2.1 f.val (List.mem_range.2 f.isLt)
  have hm : f.val ∈ t.map Step.face := List.one_le_count_iff.1 (by omega)
  obtain ⟨s, hs, hf⟩ := List.mem_map.1 hm
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hs
  refine ⟨i, Fin.ext ?_⟩
  change (t.get i).face = f.val
  rw [hi, hf]

theorem trailFace_injective {g : Incidence} {table : List (List Model)}
    {a : Assignment} {t : Trail} (ht : IsSupportTrail g table a t) :
    Function.Injective (trailFace ht) := by
  have hn : (t.map Step.face).Nodup := by
    apply List.nodup_iff_count_eq_one.2
    intro f hf
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hf
    exact ht.2.1 s.face (List.mem_range.2 (ht.2.2.1 s hs).1)
  intro i j hij
  have hval : (t.get i).face = (t.get j).face := congrArg Fin.val hij
  let im : Fin (t.map Step.face).length :=
    ⟨i.val, by simpa only [List.length_map] using i.isLt⟩
  let jm : Fin (t.map Step.face).length :=
    ⟨j.val, by simpa only [List.length_map] using j.isLt⟩
  have hg : (t.map Step.face).get im = (t.map Step.face).get jm := by
    simpa [im, jm] using hval
  have he := hn.injective_get hg
  exact Fin.ext (congrArg (fun k : Fin (t.map Step.face).length => k.val) he)

/-- A checked spanning trail is genuinely a permutation of all original
faces; it cannot omit a face or place one face twice. -/
def trailFaceEquiv {g : Incidence} {table : List (List Model)}
    {a : Assignment} {t : Trail} (ht : IsSupportTrail g table a t) :
    Fin t.length ≃ Fin g.faces.length :=
  Equiv.ofBijective (trailFace ht) ⟨trailFace_injective ht, trailFace_surjective ht⟩

/-- Local planar coordinates for each intact face and its original labeled
vertices. Polygon simplicity and embeddedness are not needed for the strip
lemma; nonempty interior supplies positive width. -/
structure FaceGeometry (g : Incidence) where
  region : Fin g.faces.length → Set Plane
  vertex : Fin g.faces.length → Nat → Plane
  vertex_mem : ∀ f v, v ∈ g.faces.getD f.val [] → vertex f v ∈ region f
  interior_nonempty : ∀ f, (interior (region f)).Nonempty

/-- A nonzero linear functional weakly supports an oriented pair of original
face vertices. This is a geometric property, independent of the checker. -/
def GeometricSupportPair {g : Incidence} (geom : FaceGeometry g)
    (f : Fin g.faces.length) (u v : Nat) : Prop :=
  ∃ d : Plane, d ≠ 0 ∧
    (∀ p ∈ geom.region f,
      d.1 * (geom.vertex f u).1 + d.2 * (geom.vertex f u).2 ≤ d.1 * p.1 + d.2 * p.2) ∧
    (∀ p ∈ geom.region f,
      d.1 * p.1 + d.2 * p.2 ≤ d.1 * (geom.vertex f v).1 + d.2 * (geom.vertex f v).2)

theorem GeometricSupportPair.symm {g : Incidence} {geom : FaceGeometry g}
    {f : Fin g.faces.length} {u v : Nat} (h : GeometricSupportPair geom f u v) :
    GeometricSupportPair geom f v u := by
  obtain ⟨d, hd, hl, hu⟩ := h
  refine ⟨-d, neg_ne_zero.mpr hd, ?_, ?_⟩
  · intro p hp
    have hb := hu p hp
    dsimp
    linarith
  · intro p hp
    have hb := hl p hp
    dsimp
    linarith

theorem support_of_orderedPair {g : Incidence} {geom : FaceGeometry g}
    {f : Fin g.faces.length} {u v : Nat}
    (h : GeometricSupportPair geom f (orderedPair u v).1 (orderedPair u v).2) :
    GeometricSupportPair geom f u v := by
  rcases le_total u v with huv | hvu
  · simpa only [orderedPair, min_eq_left huv, max_eq_right huv] using h
  · apply GeometricSupportPair.symm
    simpa only [orderedPair, min_eq_right hvu, max_eq_left hvu] using h

/-- Every pair made available by the selected model has a real supporting
functional on the corresponding intact face. -/
def ModelsGeometricallySupported {g : Incidence} (geom : FaceGeometry g)
    (table : List (List Model)) (a : Assignment) : Prop :=
  ∀ f : Fin g.faces.length, ∀ p ∈ (selectedModel table a f.val).pairs,
    GeometricSupportPair geom f p.1 p.2

theorem trail_step_support {g : Incidence} {table : List (List Model)}
    {a : Assignment} {t : Trail} (ht : IsSupportTrail g table a t)
    (geom : FaceGeometry g) (hm : ModelsGeometricallySupported geom table a)
    (i : Fin t.length) :
    GeometricSupportPair geom (trailFace ht i) (t.get i).entry (t.get i).exit := by
  apply support_of_orderedPair
  exact hm (trailFace ht i) _ (ht.2.2.1 (t.get i) (List.get_mem t i)).2.2.2.2

/-- The exact geometric support face at a checked trail position. -/
def trailSupportFace {g : Incidence} {table : List (List Model)}
    {a : Assignment} {t : Trail} (ht : IsSupportTrail g table a t)
    (geom : FaceGeometry g) (hm : ModelsGeometricallySupported geom table a)
    (i : Fin t.length) : WeakSupportFace :=
  let h := trail_step_support ht geom hm i
  let d := Classical.choose h
  let hs := Classical.choose_spec h
  let f := trailFace ht i
  let s := t.get i
  let htstep := ht.2.2.1 s (List.get_mem t i)
  WeakSupportFace.ofNonzeroInterior (geom.region f) (geom.vertex f s.entry)
    (geom.vertex f s.exit) d hs.1
    (geom.vertex_mem f s.entry htstep.2.2.1)
    (geom.vertex_mem f s.exit htstep.2.2.2.1)
    hs.2.1 hs.2.2 (geom.interior_nonempty f)

@[simp] theorem trailSupportFace_region {g : Incidence} {table : List (List Model)}
    {a : Assignment} {t : Trail} (ht : IsSupportTrail g table a t)
    (geom : FaceGeometry g) (hm : ModelsGeometricallySupported geom table a)
    (i : Fin t.length) :
    (trailSupportFace ht geom hm i).region = geom.region (trailFace ht i) := rfl

@[simp] theorem trailSupportFace_entry {g : Incidence} {table : List (List Model)}
    {a : Assignment} {t : Trail} (ht : IsSupportTrail g table a t)
    (geom : FaceGeometry g) (hm : ModelsGeometricallySupported geom table a)
    (i : Fin t.length) :
    (trailSupportFace ht geom hm i).entry = geom.vertex (trailFace ht i) (t.get i).entry := rfl

@[simp] theorem trailSupportFace_exit {g : Incidence} {table : List (List Model)}
    {a : Assignment} {t : Trail} (ht : IsSupportTrail g table a t)
    (geom : FaceGeometry g) (hm : ModelsGeometricallySupported geom table a)
    (i : Fin t.length) :
    (trailSupportFace ht geom hm i).exit = geom.vertex (trailFace ht i) (t.get i).exit := rfl

/-- A checked support trail and actual supporting-function witnesses produce
rigid maps of every intact original face, with original-label consecutive
hinges and pairwise disjoint topological interiors. `trailFaceEquiv ht`
identifies the trail positions bijectively with the original face labels. -/
theorem supportTrail_rigid_placement {g : Incidence} {table : List (List Model)}
    {a : Assignment} {t : Trail} (ht : IsSupportTrail g table a t)
    (geom : FaceGeometry g) (hm : ModelsGeometricallySupported geom table a) :
    ∃ place : Fin t.length → Plane → Plane,
      (∀ i p q, euclideanSq (place i p) (place i q) = euclideanSq p q) ∧
      (∀ i j, i.val + 1 = j.val →
        (t.get i).exit = (t.get j).entry ∧
        place i (geom.vertex (trailFace ht i) (t.get i).exit) =
          place j (geom.vertex (trailFace ht j) (t.get j).entry)) ∧
      (∀ i j, i ≠ j → Disjoint
        (interior (place i '' geom.region (trailFace ht i)))
        (interior (place j '' geom.region (trailFace ht j)))) := by
  obtain ⟨place, hr, hh, hd⟩ := exists_finite_support_strip (trailSupportFace ht geom hm)
  refine ⟨place, hr, ?_, ?_⟩
  · intro i j hij
    exact ⟨consecutive_get ht.2.2.2 i j hij, by simpa using hh i j hij⟩
  · intro i j hij
    simpa using hd i j hij

end Ununfoldability.Vertex.Minima

end
