module

public import Ununfoldability.Vertex.AntipodalCrossing
public import Ununfoldability.Vertex.Minima.QuadrilateralCoplanarity

@[expose] public section

noncomputable section

/-!
# Actual four-point hull refinements from two supporting normals

Two disjoint strict support pairs exclude both competing closed-segment
crossings: the open-segment exclusion comes from their support functionals,
and strict extremality excludes an intersection at an endpoint. A normal
to either cross-connection then supplies a weak pair on one of the other
two sides. Applying the argument twice gives precisely one of the four
graphs enumerated by `cyclicSupportGraphs 4`.

The proof includes parallel supporting edges. It uses neither a limiting
perturbation nor an assumption that the four-point hull sides were original
boundary edges. The final theorem constructs a realized enumerated model
with every other original face label recorded as an actual hull omission.
Uncompiled source draft.
-/

namespace Ununfoldability.Vertex

open Set

private theorem extreme_point_not_mem_other_segment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {x y z : E} (hx : x ∈ (convexHull ℝ s).extremePoints ℝ)
    (hy : y ∈ s) (hz : z ∈ s) (hxy : x ≠ y) (hxz : x ≠ z) :
    x ∉ segment ℝ y z := by
  intro hseg
  rcases (mem_extremePoints_iff_forall_segment.mp hx).2 y
    (subset_convexHull ℝ s hy) z (subset_convexHull ℝ s hz) hseg with heq | heq
  · exact hxy heq.symm
  · exact hxz heq.symm

/-- The open cross-segment exclusion also excludes endpoints, because all
four endpoints are strict extrema of the same actual hull. -/
theorem StrictAntipodalPair.disjoint_closed_cross_segments
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {a b c d : E}
    (hab : StrictAntipodalPair s a b) (hcd : StrictAntipodalPair s c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Disjoint (segment ℝ a c) (segment ℝ b d) := by
  have ha := extreme_point_not_mem_other_segment hab.endpoints_extreme.1
    hab.2.1 hcd.2.1 hab.2.2.1 had
  have hc := extreme_point_not_mem_other_segment hcd.endpoints_extreme.1
    hab.2.1 hcd.2.1 hbc.symm hcd.2.2.1
  have hb := extreme_point_not_mem_other_segment hab.endpoints_extreme.2
    hab.1 hcd.1 hab.2.2.1.symm hbc
  have hd := extreme_point_not_mem_other_segment hcd.endpoints_extreme.2
    hab.1 hcd.1 had.symm hcd.2.2.1.symm
  apply Set.disjoint_left.mpr
  intro z hz0 hz1
  have hz0' : z ∈ openSegment ℝ a c :=
    mem_openSegment_of_ne_left_right
      (fun heq => ha (by simpa only [← heq] using hz1))
      (fun heq => hc (by simpa only [← heq] using hz1)) hz0
  have hz1' : z ∈ openSegment ℝ b d :=
    mem_openSegment_of_ne_left_right
      (fun heq => hb (by simpa only [← heq] using hz0))
      (fun heq => hd (by simpa only [← heq] using hz0)) hz1
  exact Set.disjoint_left.mp (hab.disjoint_cross_segments hcd hac had hbc hbd)
    hz0' hz1'

/-- Reversing the second strict pair gives the other closed cross-segment
exclusion. -/
theorem StrictAntipodalPair.disjoint_other_closed_cross_segments
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {a b c d : E}
    (hab : StrictAntipodalPair s a b) (hcd : StrictAntipodalPair s c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    Disjoint (segment ℝ a d) (segment ℝ b c) :=
  hab.disjoint_closed_cross_segments hcd.symm had hac hbd hbc

namespace Minima

private theorem range_four_points {α : Type*} (a b c d : α) :
    Set.range (![a, b, c, d] : Fin 4 → α) = ({a, b, c, d} : Set α) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

/-- Restrict strict extrema to a smaller hull containing their endpoints. -/
private theorem strict_pair_endpoints_extreme_in_four
    (a b c d : Plane) (vertices : Set Plane)
    (hac : StrictAntipodalPair vertices a c)
    (hbd : StrictAntipodalPair vertices b d) :
    ∀ i : Fin 4, (![a, b, c, d] : Fin 4 → Plane) i ∈
      (convexHull ℝ (Set.range (![a, b, c, d] : Fin 4 → Plane))).extremePoints ℝ := by
  have hsub : Set.range (![a, b, c, d] : Fin 4 → Plane) ⊆ vertices := by
    rintro x ⟨i, rfl⟩
    fin_cases i
    · exact hac.1
    · exact hbd.1
    · exact hac.2.1
    · exact hbd.2.1
  have hextreme : ∀ i : Fin 4, (![a, b, c, d] : Fin 4 → Plane) i ∈
      (convexHull ℝ vertices).extremePoints ℝ := by
    intro i
    fin_cases i
    · exact hac.endpoints_extreme.1
    · exact hbd.endpoints_extreme.1
    · exact hac.endpoints_extreme.2
    · exact hbd.endpoints_extreme.2
  intro i
  exact inter_extremePoints_subset_extremePoints_of_subset (convexHull_mono hsub)
    ⟨subset_convexHull ℝ _ (Set.mem_range_self i), hextreme i⟩

/-- Two actual strict diagonal pairs on a four-point hull yield one weak
pair from each pair of opposite sides. No original boundary-edge premise
is required. -/
theorem quadrilateral_two_weak_pair_choices
    {g : Incidence} (geom : FaceGeometry g) (f : Fin g.faces.length)
    (a b c d : Nat) (vertices : Set Plane)
    (hinjective : Function.Injective
      (![geom.vertex f a, geom.vertex f b, geom.vertex f c, geom.vertex f d] : Fin 4 → Plane))
    (hac : StrictAntipodalPair vertices (geom.vertex f a) (geom.vertex f c))
    (hbd : StrictAntipodalPair vertices (geom.vertex f b) (geom.vertex f d))
    (hface : geom.region f ⊆ convexHull ℝ
      ({geom.vertex f a, geom.vertex f b, geom.vertex f c, geom.vertex f d} : Set Plane)) :
    (GeometricSupportPair geom f a d ∨ GeometricSupportPair geom f b c) ∧
      (GeometricSupportPair geom f a b ∨ GeometricSupportPair geom f c d) := by
  let p : Fin 4 → Plane :=
    ![geom.vertex f a, geom.vertex f b, geom.vertex f c, geom.vertex f d]
  have hne {i j : Fin 4} (hij : i ≠ j) : p i ≠ p j :=
    fun heq => hij (hinjective heq)
  have hext := strict_pair_endpoints_extreme_in_four
    (geom.vertex f a) (geom.vertex f b) (geom.vertex f c) (geom.vertex f d)
    vertices hac hbd
  have hdis : Disjoint (segment ℝ (geom.vertex f a) (geom.vertex f b))
      (segment ℝ (geom.vertex f c) (geom.vertex f d)) :=
    hac.disjoint_closed_cross_segments hbd
      (hne (by decide : (0 : Fin 4) ≠ 1)) (hne (by decide : (0 : Fin 4) ≠ 3))
      (hne (by decide : (2 : Fin 4) ≠ 1)) (hne (by decide : (2 : Fin 4) ≠ 3))
  have hfirst := quadrilateral_adjacent_geometric_support geom f a b c d
    hinjective hext hdis hface
  let rotate : Fin 4 → Fin 4 := ![1, 2, 3, 0]
  have hrotate : Function.Injective rotate := by decide
  have hrotated :
      (![geom.vertex f b, geom.vertex f c, geom.vertex f d, geom.vertex f a] : Fin 4 → Plane) =
        p ∘ rotate := by
    funext i
    fin_cases i <;> rfl
  have hinjective' : Function.Injective
      (![geom.vertex f b, geom.vertex f c, geom.vertex f d, geom.vertex f a] : Fin 4 → Plane) := by
    rw [hrotated]
    exact hinjective.comp hrotate
  have hext' := strict_pair_endpoints_extreme_in_four
    (geom.vertex f b) (geom.vertex f c) (geom.vertex f d) (geom.vertex f a)
    vertices hbd hac.symm
  have hdis' : Disjoint (segment ℝ (geom.vertex f b) (geom.vertex f c))
      (segment ℝ (geom.vertex f d) (geom.vertex f a)) :=
    hbd.disjoint_closed_cross_segments hac.symm
      (hne (by decide : (1 : Fin 4) ≠ 2)) (hne (by decide : (1 : Fin 4) ≠ 0))
      (hne (by decide : (3 : Fin 4) ≠ 2)) (hne (by decide : (3 : Fin 4) ≠ 0))
  have hset : ({geom.vertex f a, geom.vertex f b, geom.vertex f c, geom.vertex f d} : Set Plane) =
      {geom.vertex f b, geom.vertex f c, geom.vertex f d, geom.vertex f a} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hface' : geom.region f ⊆ convexHull ℝ
      ({geom.vertex f b, geom.vertex f c, geom.vertex f d, geom.vertex f a} : Set Plane) := by
    simpa only [hset] using hface
  have hsecond := quadrilateral_adjacent_geometric_support geom f b c d a
    hinjective' hext' hdis' hface'
  exact ⟨hfirst, hsecond.imp GeometricSupportPair.symm id⟩

/-- The exact four possibilities are computed by the existing finite
definition. This is a kernel proof expression, not a native computation. -/
theorem cyclicSupportGraphs_four : cyclicSupportGraphs 4 =
    [[(0, 1), (0, 2), (0, 3), (1, 3)],
      [(0, 1), (0, 2), (1, 2), (1, 3)],
      [(0, 2), (0, 3), (1, 3), (2, 3)],
      [(0, 2), (1, 2), (1, 3), (2, 3)]] := by
  decide +kernel

/-- One of the existing four finite support graphs is supported by the
actual face. Both original strict pairs occur in the selected graph. -/
theorem exists_supported_four_hull_graph
    {g : Incidence} (geom : FaceGeometry g) (f : Fin g.faces.length)
    (a b c d : Nat) (vertices : Set Plane)
    (hinjective : Function.Injective
      (![geom.vertex f a, geom.vertex f b, geom.vertex f c, geom.vertex f d] : Fin 4 → Plane))
    (hac : StrictAntipodalPair vertices (geom.vertex f a) (geom.vertex f c))
    (hbd : StrictAntipodalPair vertices (geom.vertex f b) (geom.vertex f d))
    (hface : geom.region f ⊆ convexHull ℝ
      ({geom.vertex f a, geom.vertex f b, geom.vertex f c, geom.vertex f d} : Set Plane)) :
    ∃ es ∈ cyclicSupportGraphs 4, (0, 2) ∈ es ∧ (1, 3) ∈ es ∧
      ∀ e ∈ onHull [a, b, c, d] es, GeometricSupportPair geom f e.1 e.2 := by
  have hsub : ({geom.vertex f a, geom.vertex f b,
      geom.vertex f c, geom.vertex f d} : Set Plane) ⊆ vertices := by
    rintro x (rfl | rfl | rfl | rfl)
    · exact hac.1
    · exact hbd.1
    · exact hac.2.1
    · exact hbd.2.1
  have hface' : geom.region f ⊆ convexHull ℝ vertices :=
    hface.trans (convexHull_mono hsub)
  have hac' := (geometricSupportPair_of_strictAntipodal geom f a c vertices hface' hac).ordered
  have hbd' := (geometricSupportPair_of_strictAntipodal geom f b d vertices hface' hbd).ordered
  obtain ⟨hfirst, hsecond⟩ := quadrilateral_two_weak_pair_choices
    geom f a b c d vertices hinjective hac hbd hface
  rcases hfirst with had | hbc <;> rcases hsecond with hab | hcd
  · refine ⟨[(0, 1), (0, 2), (0, 3), (1, 3)], by rw [cyclicSupportGraphs_four]; simp,
      by simp, by simp, ?_⟩
    intro e he
    simp only [onHull, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact hab.ordered
    · exact hac'
    · exact had.ordered
    · exact hbd'
  · refine ⟨[(0, 2), (0, 3), (1, 3), (2, 3)], by rw [cyclicSupportGraphs_four]; simp,
      by simp, by simp, ?_⟩
    intro e he
    simp only [onHull, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact hac'
    · exact had.ordered
    · exact hbd'
    · exact hcd.ordered
  · refine ⟨[(0, 1), (0, 2), (1, 2), (1, 3)], by rw [cyclicSupportGraphs_four]; simp,
      by simp, by simp, ?_⟩
    intro e he
    simp only [onHull, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact hab.ordered
    · exact hac'
    · exact hbc.ordered
    · exact hbd'
  · refine ⟨[(0, 2), (1, 2), (1, 3), (2, 3)], by rw [cyclicSupportGraphs_four]; simp,
      by simp, by simp, ?_⟩
    intro e he
    simp only [onHull, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact hac'
    · exact hbc.ordered
    · exact hbd'
    · exact hcd.ordered

private theorem four_hull_graph_mem_refinements
    {cycle : List Nat} (a b c d : Nat) (hsub : [a, b, c, d].Sublist cycle)
    (es : List Pair) (hes : es ∈ cyclicSupportGraphs 4)
    (h02 : (0, 2) ∈ es) (h13 : (1, 3) ∈ es) :
    (⟨onHull [a, b, c, d] es,
      cycle.filter (fun v => !([a, b, c, d] : List Nat).contains v),
      [a, b, c, d]⟩ : Model) ∈ refinementsFor cycle (fourPortModel [a, b, c, d]) := by
  have hlength : 4 ≤ cycle.length := by simpa using hsub.length_le
  have hpos : 0 < ((List.range (cycle.length + 1)).drop 4).length := by
    simp only [List.length_drop, List.length_range]
    omega
  have hfour : 4 ∈ (List.range (cycle.length + 1)).drop 4 := by
    have hmem := List.getElem_mem hpos
    simpa only [List.getElem_drop, List.getElem_range, Nat.add_zero] using hmem
  have htest : (fourPortModel [a, b, c, d]).hull.length = 4 ∧
      (fourPortModel [a, b, c, d]).omitted = [] := by simp [fourPortModel]
  rw [refinementsFor, if_pos htest]
  apply List.mem_flatMap.mpr
  refine ⟨4, hfour, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨[a, b, c, d], List.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
  · exact (mem_choose_iff cycle 4 [a, b, c, d]).mpr ⟨hsub, rfl⟩
  · simp [fourPortModel]
  · have hpair0 : orderedPair a c ∈ onHull [a, b, c, d] es :=
      List.mem_map.mpr ⟨(0, 2), h02, rfl⟩
    have hpair1 : orderedPair b d ∈ onHull [a, b, c, d] es :=
      List.mem_map.mpr ⟨(1, 3), h13, rfl⟩
    have hcontains : (fourPortModel [a, b, c, d]).pairs.all
        ((onHull [a, b, c, d] es).contains ·) = true := by
      simp [fourPortModel, hpair0, hpair1]
    apply List.mem_filterMap.mpr
    refine ⟨onHull [a, b, c, d] es, List.mem_map.mpr ⟨es, hes, rfl⟩, ?_⟩
    simp only [hcontains, ↓reduceIte]

/-- Actual four-point hull geometry gives a supported member of the
existing refinement table and genuine hull inclusions for every omission.
The omitted labels need not be convex or nonflat original corners. -/
theorem exists_realized_four_hull_refinement
    {g : Incidence} (geom : FaceGeometry g) (f : Fin g.faces.length)
    (a b c d : Nat) (hsub : [a, b, c, d].Sublist (g.faces.getD f.val []))
    (hinjective : Function.Injective
      (![geom.vertex f a, geom.vertex f b, geom.vertex f c, geom.vertex f d] : Fin 4 → Plane))
    (hac : StrictAntipodalPair (faceVertices geom f : Set Plane)
      (geom.vertex f a) (geom.vertex f c))
    (hbd : StrictAntipodalPair (faceVertices geom f : Set Plane)
      (geom.vertex f b) (geom.vertex f d))
    (hface : geom.region f ⊆ convexHull ℝ
      ({geom.vertex f a, geom.vertex f b, geom.vertex f c, geom.vertex f d} : Set Plane)) :
    ∃ m ∈ refinementsFor (g.faces.getD f.val []) (fourPortModel [a, b, c, d]),
      m.hull = [a, b, c, d] ∧ FaceModelRealized geom f m ∧ FaceModelHullExtreme geom f m := by
  obtain ⟨es, hes, h02, h13, hsupported⟩ := exists_supported_four_hull_graph
    geom f a b c d (faceVertices geom f : Set Plane) hinjective hac hbd hface
  let m : Model := ⟨onHull [a, b, c, d] es,
    (g.faces.getD f.val []).filter (fun v => !([a, b, c, d] : List Nat).contains v),
    [a, b, c, d]⟩
  have himage : geom.vertex f '' (([a, b, c, d] : List Nat).toFinset : Set Nat) =
      ({geom.vertex f a, geom.vertex f b, geom.vertex f c, geom.vertex f d} : Set Plane) := by
    simp
  refine ⟨m, four_hull_graph_mem_refinements a b c d hsub es hes h02 h13,
    rfl, ?_, ?_⟩
  · refine ⟨hsupported, fun v hv => hsub.subset hv, ?_⟩
    intro v hv
    have hv' : v ∈ g.faces.getD f.val [] ∧ v ∉ ([a, b, c, d] : List Nat) := by
      simpa [m] using hv
    refine ⟨hv'.1, hv'.2, ?_⟩
    change geom.vertex f v ∈ convexHull ℝ
      (geom.vertex f '' (([a, b, c, d] : List Nat).toFinset : Set Nat))
    rw [himage]
    exact hface (geom.vertex_mem f v hv'.1)
  · intro v hv
    change v ∈ ([a, b, c, d] : List Nat) at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact hac.endpoints_extreme.1
    · exact hbd.endpoints_extreme.1
    · exact hac.endpoints_extreme.2
    · exact hbd.endpoints_extreme.2

/-- Unsorting the stored endpoint labels retains the strict witness. -/
theorem strictAntipodalPair_of_ordered (point : Nat → Plane) (vertices : Set Plane)
    {u v : Nat}
    (h : StrictAntipodalPair vertices (point (orderedPair u v).1) (point (orderedPair u v).2)) :
    StrictAntipodalPair vertices (point u) (point v) := by
  rcases le_total u v with huv | hvu
  · simpa only [orderedPair, min_eq_left huv, max_eq_right huv] using h
  · simpa only [orderedPair, min_eq_right hvu, max_eq_left hvu] using h.symm

/-- The preserved strict witnesses in conservative model selection supply
the two diagonal hypotheses of the four-hull refinement theorem. -/
theorem exists_realized_four_hull_refinement_of_strict_model
    {g : Incidence} (geom : FaceGeometry g) (f : Fin g.faces.length)
    (a b c d : Nat) (hsub : [a, b, c, d].Sublist (g.faces.getD f.val []))
    (hinjective : Function.Injective
      (![geom.vertex f a, geom.vertex f b, geom.vertex f c, geom.vertex f d] : Fin 4 → Plane))
    (hstrict : FaceModelStrict geom f (fourPortModel [a, b, c, d]))
    (hface : geom.region f ⊆ convexHull ℝ
      ({geom.vertex f a, geom.vertex f b, geom.vertex f c, geom.vertex f d} : Set Plane)) :
    ∃ m ∈ refinementsFor (g.faces.getD f.val []) (fourPortModel [a, b, c, d]),
      m.hull = [a, b, c, d] ∧ FaceModelRealized geom f m ∧ FaceModelHullExtreme geom f m := by
  have hac := strictAntipodalPair_of_ordered (geom.vertex f) (faceVertices geom f : Set Plane)
    (hstrict (orderedPair a c) (by simp [fourPortModel]))
  have hbd := strictAntipodalPair_of_ordered (geom.vertex f) (faceVertices geom f : Set Plane)
    (hstrict (orderedPair b d) (by simp [fourPortModel]))
  exact exists_realized_four_hull_refinement geom f a b c d hsub hinjective hac hbd hface

end Minima

end Ununfoldability.Vertex

end
