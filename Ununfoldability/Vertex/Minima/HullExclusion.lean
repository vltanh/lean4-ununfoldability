module

public import Ununfoldability.Vertex.Minima.Certificate
public import Ununfoldability.Vertex.Minima.HullGeometry
public import Ununfoldability.Vertex.Minima.HullCardinality

@[expose] public section

/-!
# Geometric soundness of the finite global-hull exclusion

This module connects the actual `HullExcluded` predicate used by the replay
to spatial point coordinates. Its hypotheses are distinct, full-dimensional
vertices and the local convex-hull inclusions recorded by a model. There is
no assumption that an exclusion test is sound or that the surface unfolds.
-/

namespace Ununfoldability.Vertex.Minima

open Set

abbrev Space := Fin 3 → ℝ

/-- Concrete local meaning of the omitted vertices of selected models.
All labels are bounded; each omitted point is in the hull of the listed
local generators, and is not itself a listed generator. -/
def LocalHullOmissions (g : Incidence) (table : List (List Model))
    (a : Assignment) (point : Nat → Space) : Prop :=
  ∀ f ∈ List.range g.faces.length,
    let m := selectedModel table a f
    (∀ v ∈ m.hull, v < g.vertices) ∧
    (∀ v ∈ m.omitted, v < g.vertices ∧ v ∉ m.hull ∧
      point v ∈ convexHull ℝ (point '' (m.hull.toFinset : Set Nat)))

theorem mem_omittedVertices {g : Incidence} {table : List (List Model)}
    {a : Assignment} {v : Nat} :
    v ∈ omittedVertices g table a ↔
      ∃ f ∈ List.range g.faces.length, v ∈ (selectedModel table a f).omitted := by
  simp [omittedVertices]

theorem omittedVertices_bounded {g : Incidence} {table : List (List Model)}
    {a : Assignment} {point : Nat → Space}
    (hlocal : LocalHullOmissions g table a point) :
    ∀ v ∈ omittedVertices g table a, v < g.vertices := by
  intro v hv
  obtain ⟨f, hf, hv⟩ := mem_omittedVertices.mp hv
  exact ((hlocal f hf).2 v hv).1

theorem omittedVertices_nonextreme {g : Incidence} {table : List (List Model)}
    {a : Assignment} {point : Nat → Space}
    (hinjective : Set.InjOn point (Finset.range g.vertices : Set Nat))
    (hlocal : LocalHullOmissions g table a point) :
    ∀ v ∈ omittedVertices g table a,
      point v ∉ (convexHull ℝ (point '' (Finset.range g.vertices : Set Nat))).extremePoints ℝ := by
  intro v hv
  obtain ⟨f, hf, hv⟩ := mem_omittedVertices.mp hv
  have hl := hlocal f hf
  have hvdata := hl.2 v hv
  refine omitted_local_hull_point_not_global_extreme ?_ hvdata.2.2 ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, Finset.mem_range.mpr (hl.1 w (List.mem_toFinset.mp hw)), rfl⟩
  · rintro ⟨w, hw, heq⟩
    have hw' := List.mem_toFinset.mp hw
    have heq' : w = v := hinjective
      (Finset.mem_range.mpr (hl.1 w hw')) (Finset.mem_range.mpr hvdata.1) heq
    exact hvdata.2.1 (heq' ▸ hw')

private theorem eraseDups_nat_nodup (xs : List Nat) : xs.eraseDups.Nodup := by
  have aux : ∀ n, ∀ ys : List Nat, ys.length = n → ys.eraseDups.Nodup := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro ys hlen
      cases ys with
      | nil => simp
      | cons y ys =>
        rw [List.eraseDups_cons, List.nodup_cons]
        constructor
        · simp [List.mem_eraseDups]
        · apply ih _ ?_ _ rfl
          have hf := List.length_filter_le (fun z => !(z == y)) ys
          simp only [List.length_cons] at hlen
          omega
  exact aux xs.length xs rfl

/-- The exact global-hull rejection in the support checker is impossible
for distinct spatial vertices spanning three-dimensional affine space and
realizing the model's local hull inclusions. -/
theorem not_hullExcluded_of_local_hulls {g : Incidence}
    {table : List (List Model)} {a : Assignment} {point : Nat → Space}
    (hinjective : Set.InjOn point (Finset.range g.vertices : Set Nat))
    (hspan : affineSpan ℝ (point '' (Finset.range g.vertices : Set Nat)) = ⊤)
    (hlocal : LocalHullOmissions g table a point) :
    ¬ HullExcluded g table a := by
  classical
  let labels := (omittedVertices g table a).toFinset
  have hlabels : labels ⊆ Finset.range g.vertices := by
    intro v hv
    exact Finset.mem_range.mpr
      (omittedVertices_bounded hlocal v (List.mem_toFinset.mp hv))
  have himage : labels.image point ⊆ (Finset.range g.vertices).image point :=
    Finset.image_subset_image hlabels
  have hbound := nonextreme_omission_card_three
    ((Finset.range g.vertices).image point) (labels.image point) himage
    (by simpa only [Finset.coe_image] using hspan) ?_
  · have hcardImage : (labels.image point).card = labels.card :=
      Finset.card_image_of_injOn (hinjective.mono hlabels)
    have hcardAll : ((Finset.range g.vertices).image point).card = g.vertices := by
      rw [Finset.card_image_of_injOn hinjective, Finset.card_range]
    have hcardLabels : labels.card = (omittedVertices g table a).length := by
      apply List.toFinset_card_of_nodup
      exact eraseDups_nat_nodup _
    rw [hcardImage, hcardAll, hcardLabels] at hbound
    exact Nat.not_lt.mpr hbound
  · intro p hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    simpa only [Finset.coe_image] using omittedVertices_nonextreme
      hinjective hlocal v (List.mem_toFinset.mp hv)

end Ununfoldability.Vertex.Minima
