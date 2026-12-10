module

public import Ununfoldability.Vertex.Minima.StrictRefinement
public import Ununfoldability.Vertex.Minima.QuadrilateralRefinement
public import Ununfoldability.Vertex.Minima.CornerExclusion
public import Ununfoldability.Vertex.PolygonSupportOrder

@[expose] public section

noncomputable section

/-! Actual strict support graphs on the original polygon's extreme vertices.
No maximal-edge or limiting-perturbation premise is used. Uncompiled draft. -/

namespace Ununfoldability.Vertex.Minima

open Set

def actualHullLabels {g : Incidence} (geom : FaceGeometry g)
    (f : Fin g.faces.length) : List Nat := by
  classical
  exact (g.faces.getD f.val []).filter fun v =>
    geom.vertex f v ∈ (convexHull ℝ (faceVertices geom f : Set Plane)).extremePoints ℝ

@[simp] theorem mem_actualHullLabels {g : Incidence} (geom : FaceGeometry g)
    (f : Fin g.faces.length) (v : Nat) :
    v ∈ actualHullLabels geom f ↔ v ∈ g.faces.getD f.val [] ∧
      geom.vertex f v ∈ (convexHull ℝ (faceVertices geom f : Set Plane)).extremePoints ℝ := by
  classical
  simp only [actualHullLabels, List.mem_filter, decide_eq_true_eq]

theorem actualHullLabels_sublist {g : Incidence} (geom : FaceGeometry g)
    (f : Fin g.faces.length) : (actualHullLabels geom f).Sublist (g.faces.getD f.val []) :=
  List.filter_sublist

theorem actualHullLabels_image {g : Incidence} (geom : FaceGeometry g)
    (f : Fin g.faces.length) :
    geom.vertex f '' ((actualHullLabels geom f).toFinset : Set Nat) =
      (convexHull ℝ (faceVertices geom f : Set Plane)).extremePoints ℝ := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ((mem_actualHullLabels geom f v).mp (List.mem_toFinset.mp hv)).2
  · intro hx
    have hxv : x ∈ faceVertices geom f := extremePoints_convexHull_subset hx
    obtain ⟨v, hv, rfl⟩ := (mem_faceVertices geom f x).mp hxv
    exact ⟨v, List.mem_toFinset.mpr ((mem_actualHullLabels geom f v).mpr ⟨hv, hx⟩), rfl⟩

theorem actualHullLabels_convexHull {g : Incidence} (geom : FaceGeometry g)
    (f : Fin g.faces.length) :
    convexHull ℝ (geom.vertex f '' ((actualHullLabels geom f).toFinset : Set Nat)) =
      convexHull ℝ (faceVertices geom f : Set Plane) := by
  rw [actualHullLabels_image]
  exact convexHull_extremePoints_of_finite (faceVertices geom f).finite_toSet

private theorem sublist_index_strict_pair_exclusions
    {cycle hull : List Nat} {point : Nat → Plane}
    (hboundary : SimplePolygonBoundary cycle point) (hsub : hull.Sublist cycle)
    (vertices : Set Plane)
    (hvertices : ∀ i < cycle.length, polygonVertexAt cycle point i ∈ vertices)
    (i j k l : Fin hull.length) (hij : i < j) (hjk : j < k) (hkl : k < l) :
    ¬ (StrictAntipodalPair vertices (point (hull.get i)) (point (hull.get j)) ∧
      StrictAntipodalPair vertices (point (hull.get k)) (point (hull.get l))) ∧
    ¬ (StrictAntipodalPair vertices (point (hull.get i)) (point (hull.get l)) ∧
      StrictAntipodalPair vertices (point (hull.get j)) (point (hull.get k))) := by
  obtain ⟨e, he⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsub
  have hvalue (r : Fin hull.length) :
      polygonVertexAt cycle point (e r).val = point (hull.get r) := by
    unfold polygonVertexAt
    rw [List.getD_eq_get cycle 0 (e r), ← he r]
  simpa only [hvalue] using strict_pairs_not_adjacent_on_simple_boundary_indices
    hboundary vertices hvertices (e i).val (e j).val (e k).val (e l).val
    (e.strictMono hij) (e.strictMono hjk) (e.strictMono hkl) (e l).isLt

/-- Compatibility is proved in the original polygon boundary order, then
restricted to its increasing hull-label subsequence. -/
theorem strict_pairs_cyclicCompatible_on_sublist
    {cycle hull : List Nat} {point : Nat → Plane}
    (hboundary : SimplePolygonBoundary cycle point) (hsub : hull.Sublist cycle)
    (vertices : Set Plane)
    (hvertices : ∀ i < cycle.length, polygonVertexAt cycle point i ∈ vertices)
    (e q : Pair) (he : e ∈ allPairs (List.range hull.length))
    (hq : q ∈ allPairs (List.range hull.length))
    (hp : StrictAntipodalPair vertices (point (hull.getD e.1 0)) (point (hull.getD e.2 0)))
    (hr : StrictAntipodalPair vertices (point (hull.getD q.1 0)) (point (hull.getD q.2 0))) :
    cyclicCompatible e q = true := by
  obtain ⟨helt, hen⟩ := allPairs_range_endpoints he
  obtain ⟨hqlt, hqn⟩ := allPairs_range_endpoints hq
  by_cases hshare : e.1 = q.1 ∨ e.1 = q.2 ∨ e.2 = q.1 ∨ e.2 = q.2
  · rcases hshare with h | h | h | h <;> simp [cyclicCompatible, h]
  have hne : e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2 := by tauto
  by_cases halt : (e.1 < q.1 ∧ q.1 < e.2 ∧ e.2 < q.2) ∨
      (q.1 < e.1 ∧ e.1 < q.2 ∧ q.2 < e.2)
  · rcases halt with h | h <;> simp [cyclicCompatible, h.1, h.2.1, h.2.2]
  have hcases : (e.1 < e.2 ∧ e.2 < q.1 ∧ q.1 < q.2) ∨
      (q.1 < q.2 ∧ q.2 < e.1 ∧ e.1 < e.2) ∨
      (e.1 < q.1 ∧ q.1 < q.2 ∧ q.2 < e.2) ∨
      (q.1 < e.1 ∧ e.1 < e.2 ∧ e.2 < q.2) := by omega
  have hp' : StrictAntipodalPair vertices
      (point (hull.get ⟨e.1, by omega⟩)) (point (hull.get ⟨e.2, hen⟩)) := by
    rw [List.getD_eq_getElem hull 0 (by omega : e.1 < hull.length),
      List.getD_eq_getElem hull 0 hen] at hp
    exact hp
  have hr' : StrictAntipodalPair vertices
      (point (hull.get ⟨q.1, by omega⟩)) (point (hull.get ⟨q.2, hqn⟩)) := by
    rw [List.getD_eq_getElem hull 0 (by omega : q.1 < hull.length),
      List.getD_eq_getElem hull 0 hqn] at hr
    exact hr
  exfalso
  rcases hcases with h | h | h | h
  · exact (sublist_index_strict_pair_exclusions hboundary hsub vertices hvertices
      ⟨e.1, by omega⟩ ⟨e.2, hen⟩ ⟨q.1, by omega⟩ ⟨q.2, hqn⟩ h.1 h.2.1 h.2.2).1 ⟨hp', hr'⟩
  · exact (sublist_index_strict_pair_exclusions hboundary hsub vertices hvertices
      ⟨q.1, by omega⟩ ⟨q.2, hqn⟩ ⟨e.1, by omega⟩ ⟨e.2, hen⟩ h.1 h.2.1 h.2.2).1 ⟨hr', hp'⟩
  · exact (sublist_index_strict_pair_exclusions hboundary hsub vertices hvertices
      ⟨e.1, by omega⟩ ⟨q.1, by omega⟩ ⟨q.2, hqn⟩ ⟨e.2, hen⟩ h.1 h.2.1 h.2.2).2 ⟨hp', hr'⟩
  · exact (sublist_index_strict_pair_exclusions hboundary hsub vertices hvertices
      ⟨q.1, by omega⟩ ⟨e.1, by omega⟩ ⟨e.2, hen⟩ ⟨q.2, hqn⟩ h.1 h.2.1 h.2.2).2 ⟨hr', hp'⟩

/-- Every actual extreme label has a distinct strict partner among the
same actual hull labels.  Nontriviality is supplied by two distinct labels. -/
theorem actualHullLabels_strict_neighbor {g : Incidence} (geom : FaceGeometry g)
    (f : Fin g.faces.length)
    (hboundary : SimplePolygonBoundary (g.faces.getD f.val []) (geom.vertex f))
    (hsize : 2 ≤ (actualHullLabels geom f).length)
    (i : Nat) (hi : i < (actualHullLabels geom f).length) :
    ∃ j < (actualHullLabels geom f).length, i ≠ j ∧
      StrictAntipodalPair (faceVertices geom f : Set Plane)
        (geom.vertex f ((actualHullLabels geom f).getD i 0))
        (geom.vertex f ((actualHullLabels geom f).getD j 0)) := by
  classical
  let hull := actualHullLabels geom f
  change 2 ≤ hull.length at hsize
  let a := hull.getD i 0
  have ha : a ∈ hull := polygon_getD_mem hull i hi
  have ha' := (mem_actualHullLabels geom f a).mp ha
  let j₀ : Nat := if i = 0 then 1 else 0
  have hj₀ : j₀ < hull.length := by dsimp [j₀]; split_ifs <;> omega
  have hij₀ : i ≠ j₀ := by dsimp [j₀]; split_ifs <;> omega
  let b₀ := hull.getD j₀ 0
  have hb₀ : b₀ ∈ hull := polygon_getD_mem hull j₀ hj₀
  have hnodup : hull.Nodup := hboundary.cycle_nodup.sublist (actualHullLabels_sublist geom f)
  have hlabel : b₀ ≠ a := by
    intro heq
    have hget : hull.get ⟨j₀, hj₀⟩ = hull.get ⟨i, hi⟩ := by
      change hull.getD j₀ 0 = hull.getD i 0 at heq
      rw [List.getD_eq_getElem hull 0 hj₀, List.getD_eq_getElem hull 0 hi] at heq
      exact heq
    have heqi := hnodup.injective_get hget
    exact hij₀ (congrArg Fin.val heqi).symm
  have hpoint : geom.vertex f b₀ ≠ geom.vertex f a := by
    intro heq
    exact hlabel (hboundary.vertex_inj
      (List.mem_toFinset.mpr ((mem_actualHullLabels geom f b₀).mp hb₀).1)
      (List.mem_toFinset.mpr ha'.1) heq)
  have hb₀v : geom.vertex f b₀ ∈ faceVertices geom f :=
    (mem_faceVertices geom f _).mpr ⟨b₀, ((mem_actualHullLabels geom f b₀).mp hb₀).1, rfl⟩
  obtain ⟨b, hb, hba, L, hL, hmax, hmin⟩ :=
    finite_extreme_incident_strict_antipodal (faceVertices geom f).finite_toSet
      ha'.2 ⟨geom.vertex f b₀, hb₀v, hpoint⟩
  have hs : StrictAntipodalPair (faceVertices geom f : Set Plane) (geom.vertex f a) b :=
    ⟨(mem_faceVertices geom f _).mpr ⟨a, ha'.1, rfl⟩, hb, hba.symm, L, hL, hmax, hmin⟩
  have hbext := hs.endpoints_extreme.2
  rw [← actualHullLabels_image geom f] at hbext
  obtain ⟨v, hv, rfl⟩ := hbext
  have hv' : v ∈ hull := List.mem_toFinset.mp hv
  let j := hull.idxOf v
  have hj : j < hull.length := List.idxOf_lt_length_of_mem hv'
  have hjv : hull.getD j 0 = v := by
    rw [List.getD_eq_get hull 0 ⟨j, hj⟩]
    exact List.idxOf_get hj
  refine ⟨j, hj, ?_, ?_⟩
  · intro heq
    apply hba
    rw [← hjv, ← heq]
  · change StrictAntipodalPair _ (geom.vertex f a) (geom.vertex f (hull.getD j 0))
    rwa [hjv]

theorem exists_actual_strict_hull_graph {g : Incidence} (geom : FaceGeometry g)
    (f : Fin g.faces.length)
    (hboundary : SimplePolygonBoundary (g.faces.getD f.val []) (geom.vertex f))
    (hsize : 2 ≤ (actualHullLabels geom f).length) :
    ∃ es ∈ allCyclicSupportGraphs (actualHullLabels geom f).length,
      (∀ e ∈ es, StrictAntipodalPair (faceVertices geom f : Set Plane)
        (geom.vertex f ((actualHullLabels geom f).getD e.1 0))
        (geom.vertex f ((actualHullLabels geom f).getD e.2 0))) ∧
      ∀ i < (actualHullLabels geom f).length,
      ∀ j < (actualHullLabels geom f).length, i ≠ j →
        StrictAntipodalPair (faceVertices geom f : Set Plane)
          (geom.vertex f ((actualHullLabels geom f).getD i 0))
          (geom.vertex f ((actualHullLabels geom f).getD j 0)) → orderedPair i j ∈ es := by
  apply exists_allCyclicSupportGraph
    (actualHullLabels geom f).length (fun i j =>
      StrictAntipodalPair (faceVertices geom f : Set Plane)
        (geom.vertex f ((actualHullLabels geom f).getD i 0))
        (geom.vertex f ((actualHullLabels geom f).getD j 0)))
  · intro i j h
    exact h.symm
  · exact actualHullLabels_strict_neighbor geom f hboundary hsize
  · intro e he q hq hp hr
    exact strict_pairs_cyclicCompatible_on_sublist hboundary
      (actualHullLabels_sublist geom f) (faceVertices geom f : Set Plane)
      (fun i hi => (mem_faceVertices geom f _).mpr
        ⟨(g.faces.getD f.val []).getD i 0, polygon_getD_mem _ i hi, rfl⟩)
      e q he hq hp hr

private theorem hull_getD_idxOf {hull : List Nat} {v : Nat} (hv : v ∈ hull) :
    hull.getD (hull.idxOf v) 0 = v := by
  have hi := List.idxOf_lt_length_of_mem hv
  rw [List.getD_eq_get hull 0 ⟨hull.idxOf v, hi⟩]
  exact List.idxOf_get hi

private theorem onHull_orderedPair (hull : List Nat) (i j : Nat) :
    orderedPair (hull.getD (orderedPair i j).1 0) (hull.getD (orderedPair i j).2 0) =
      orderedPair (hull.getD i 0) (hull.getD j 0) := by
  rcases le_total i j with hij | hji
  · simp only [orderedPair, min_eq_left hij, max_eq_right hij]
  · simp only [orderedPair, min_eq_right hji, max_eq_left hji, min_comm, max_comm]

private theorem actual_hull_model_realized {g : Incidence} (geom : FaceGeometry g)
    (f : Fin g.faces.length)
    (hface : geom.region f ⊆ convexHull ℝ (faceVertices geom f : Set Plane))
    (pairs : List Pair)
    (hsupport : ∀ e ∈ pairs, GeometricSupportPair geom f e.1 e.2) :
    FaceModelRealized geom f
      ⟨pairs, (g.faces.getD f.val []).filter (fun v => !(actualHullLabels geom f).contains v),
        actualHullLabels geom f⟩ ∧
    FaceModelHullExtreme geom f
      ⟨pairs, (g.faces.getD f.val []).filter (fun v => !(actualHullLabels geom f).contains v),
        actualHullLabels geom f⟩ := by
  refine ⟨⟨hsupport, ?_, ?_⟩, ?_⟩
  · intro v hv
    exact ((mem_actualHullLabels geom f v).mp hv).1
  · intro v hv
    obtain ⟨hmem, hnot⟩ := List.mem_filter.mp hv
    have hv' : v ∈ g.faces.getD f.val [] ∧ v ∉ actualHullLabels geom f := by
      refine ⟨hmem, fun h => ?_⟩
      change (!(actualHullLabels geom f).contains v) = true at hnot
      rw [List.contains_iff_mem.mpr h] at hnot
      contradiction
    refine ⟨hv'.1, hv'.2, ?_⟩
    rw [actualHullLabels_convexHull]
    exact hface (geom.vertex_mem f v hv'.1)
  · intro v hv
    exact ((mem_actualHullLabels geom f v).mp hv).2

/-- A hull with at least five vertices supplies an actual supported member
of the enlarged refinement table; every original strict port is preserved. -/
theorem exists_realized_large_hull_refinement {g : Incidence}
    (geom : FaceGeometry g) (f : Fin g.faces.length) (m : Model)
    (hboundary : SimplePolygonBoundary (g.faces.getD f.val []) (geom.vertex f))
    (hface : geom.region f ⊆ convexHull ℝ (faceVertices geom f : Set Plane))
    (hm : m.hull.length = 4 ∧ m.omitted = [])
    (hports : ∀ v ∈ m.hull, v ∈ actualHullLabels geom f)
    (hpairs : ∀ p ∈ m.pairs,
      p.1 ∈ m.hull ∧ p.2 ∈ m.hull ∧ orderedPair p.1 p.2 = p)
    (hstrict : FaceModelStrict geom f m)
    (hlarge : 5 ≤ (actualHullLabels geom f).length) :
    ∃ r ∈ strictRefinementsFor (g.faces.getD f.val []) m,
      FaceModelRealized geom f r ∧ FaceModelHullExtreme geom f r := by
  let hull := actualHullLabels geom f
  obtain ⟨es, hes, hstrictes, hcontains⟩ :=
    exists_actual_strict_hull_graph geom f hboundary (by omega)
  have hpreserve : ∀ p ∈ m.pairs, p ∈ onHull hull es := by
    intro p hp
    obtain ⟨hpl, hpr, hordered⟩ := hpairs p hp
    have hu := hports p.1 hpl
    have hv := hports p.2 hpr
    let i := hull.idxOf p.1
    let j := hull.idxOf p.2
    have hi : i < hull.length := List.idxOf_lt_length_of_mem hu
    have hj : j < hull.length := List.idxOf_lt_length_of_mem hv
    have hiv : hull.getD i 0 = p.1 := hull_getD_idxOf hu
    have hjv : hull.getD j 0 = p.2 := hull_getD_idxOf hv
    have hR := hstrict p hp
    have hij : i ≠ j := by
      intro heq
      exact hR.2.2.1 (by rw [← hiv, ← hjv, heq])
    have hed : orderedPair i j ∈ es := hcontains i hi j hj hij (by
      change StrictAntipodalPair _ (geom.vertex f (hull.getD i 0)) (geom.vertex f (hull.getD j 0))
      rwa [hiv, hjv])
    apply List.mem_map.mpr
    refine ⟨orderedPair i j, hed, ?_⟩
    rw [onHull_orderedPair, hiv, hjv, hordered]
  have hsupport : ∀ e ∈ onHull hull es, GeometricSupportPair geom f e.1 e.2 := by
    intro e he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    exact (geometricSupportPair_of_strictAntipodal geom f
      (hull.getD q.1 0) (hull.getD q.2 0) (faceVertices geom f : Set Plane)
      hface (hstrictes q hq)).ordered
  refine ⟨⟨onHull hull es,
      (g.faces.getD f.val []).filter (fun v => !hull.contains v), hull⟩,
    strictRefinementsFor_mem hm (actualHullLabels_sublist geom f) (by omega)
      hports es ?_ hpreserve, ?_⟩
  · unfold mixedHullGraphs
    rw [if_neg (show (actualHullLabels geom f).length ≠ 4 by omega)]
    exact hes
  · exact actual_hull_model_realized geom f hface (onHull hull es) hsupport

private theorem strict_pair_ordered_idempotent (a b : Nat) :
    orderedPair (orderedPair a b).1 (orderedPair a b).2 = orderedPair a b := by
  rcases le_total a b with h | h <;>
    simp [orderedPair, min_eq_left h, max_eq_right h, min_eq_right h, max_eq_left h]

/-- Exact original-model shapes provide the endpoint bookkeeping used by
the larger-hull theorem. -/
theorem fourPortModel_endpoint_data (a b c d : Nat) :
    ∀ p ∈ (fourPortModel [a, b, c, d]).pairs,
      p.1 ∈ (fourPortModel [a, b, c, d]).hull ∧
      p.2 ∈ (fourPortModel [a, b, c, d]).hull ∧ orderedPair p.1 p.2 = p := by
  intro p hp
  have hp' : p = orderedPair a c ∨ p = orderedPair b d := by
    simpa [fourPortModel] using hp
  rcases hp' with rfl | rfl
  · refine ⟨?_, ?_, strict_pair_ordered_idempotent a c⟩
    · rcases le_total a c with h | h <;> simp [fourPortModel, orderedPair, min_eq_left h, min_eq_right h]
    · rcases le_total a c with h | h <;> simp [fourPortModel, orderedPair, max_eq_right h, max_eq_left h]
  · refine ⟨?_, ?_, strict_pair_ordered_idempotent b d⟩
    · rcases le_total b d with h | h <;> simp [fourPortModel, orderedPair, min_eq_left h, min_eq_right h]
    · rcases le_total b d with h | h <;> simp [fourPortModel, orderedPair, max_eq_right h, max_eq_left h]

/-- Every conservative geometric model has a geometrically realized member
of the enlarged refinement table.  Actual hull selection is internal to the
proof; no perturbation certificate or model-index premise is supplied. -/
theorem exists_realized_strict_refinement {g : Incidence}
    (geom : FaceGeometry g) (f : Fin g.faces.length) (m : Model)
    (hboundary : SimplePolygonBoundary (g.faces.getD f.val []) (geom.vertex f))
    (hface : geom.region f ⊆ convexHull ℝ (faceVertices geom f : Set Plane))
    (hm : m ∈ modelsFor (g.faces.getD f.val []))
    (hreal : FaceModelRealized geom f m)
    (hextreme : FaceModelHullExtreme geom f m)
    (hstrict : FaceModelStrict geom f m) :
    ∃ r ∈ strictRefinementsFor (g.faces.getD f.val []) m,
      FaceModelRealized geom f r ∧ FaceModelHullExtreme geom f r := by
  classical
  rcases conservative_model_shape hm with
    ⟨hull, hsub, hlen, rfl⟩ | ⟨ports, hsub, hlen, rfl⟩
  · refine ⟨triangularModel (g.faces.getD f.val []) hull, ?_, hreal, hextreme⟩
    simp [strictRefinementsFor, triangularModel, hlen]
  · obtain ⟨a, b, c, d, rfl⟩ := List.length_eq_four.mp hlen
    have hports : ∀ v ∈ ([a, b, c, d] : List Nat), v ∈ actualHullLabels geom f := by
      intro v hv
      exact (mem_actualHullLabels geom f v).mpr ⟨hsub.subset hv, hextreme v hv⟩
    have hsub' : [a, b, c, d].Sublist (actualHullLabels geom f) := by
      have hs := hsub.filter (fun v => decide
        (geom.vertex f v ∈ (convexHull ℝ (faceVertices geom f : Set Plane)).extremePoints ℝ))
      have heq : ([a, b, c, d] : List Nat).filter (fun v => decide
          (geom.vertex f v ∈ (convexHull ℝ (faceVertices geom f : Set Plane)).extremePoints ℝ)) =
          [a, b, c, d] := by
        apply List.filter_eq_self.mpr
        intro v hv
        exact decide_eq_true (hextreme v hv)
      rw [heq] at hs
      exact hs
    have hcard : 4 ≤ (actualHullLabels geom f).length := by simpa using hsub'.length_le
    by_cases hfour : (actualHullLabels geom f).length = 4
    · have hhull : actualHullLabels geom f = [a, b, c, d] :=
        (hsub'.eq_of_length (by simpa using hfour.symm)).symm
      have hhullImage : geom.vertex f '' ((actualHullLabels geom f).toFinset : Set Nat) =
          ({geom.vertex f a, geom.vertex f b, geom.vertex f c, geom.vertex f d} : Set Plane) := by
        rw [hhull]
        simp
      have hface' : geom.region f ⊆ convexHull ℝ
          ({geom.vertex f a, geom.vertex f b, geom.vertex f c, geom.vertex f d} : Set Plane) := by
        rw [← hhullImage, actualHullLabels_convexHull]
        exact hface
      have hn : ([a, b, c, d] : List Nat).Nodup := hboundary.cycle_nodup.sublist hsub
      have hget (i : Fin 4) :
          (![geom.vertex f a, geom.vertex f b, geom.vertex f c, geom.vertex f d] : Fin 4 → Plane) i =
            geom.vertex f (([a, b, c, d] : List Nat).get i) := by
        fin_cases i <;> rfl
      have hinj : Function.Injective
          (![geom.vertex f a, geom.vertex f b, geom.vertex f c, geom.vertex f d] : Fin 4 → Plane) := by
        intro i j hij
        apply hn.injective_get
        apply hboundary.vertex_inj
          (List.mem_toFinset.mpr (hsub.subset (List.get_mem [a, b, c, d] i)))
          (List.mem_toFinset.mpr (hsub.subset (List.get_mem [a, b, c, d] j)))
        simpa only [hget] using hij
      have hac := strictAntipodalPair_of_ordered (geom.vertex f) (faceVertices geom f : Set Plane)
        (hstrict (orderedPair a c) (by simp [fourPortModel]))
      have hbd := strictAntipodalPair_of_ordered (geom.vertex f) (faceVertices geom f : Set Plane)
        (hstrict (orderedPair b d) (by simp [fourPortModel]))
      obtain ⟨es, hes, h02, h13, hs⟩ := exists_supported_four_hull_graph
        geom f a b c d (faceVertices geom f : Set Plane) hinj hac hbd hface'
      have hrequired : ∀ p ∈ (fourPortModel [a, b, c, d]).pairs,
          p ∈ onHull [a, b, c, d] es := by
        intro p hp
        have hp' : p = orderedPair a c ∨ p = orderedPair b d := by
          simpa [fourPortModel] using hp
        rcases hp' with rfl | rfl
        · exact List.mem_map.mpr ⟨(0, 2), h02, rfl⟩
        · exact List.mem_map.mpr ⟨(1, 3), h13, rfl⟩
      refine ⟨⟨onHull [a, b, c, d] es,
        (g.faces.getD f.val []).filter (fun v => !([a, b, c, d] : List Nat).contains v),
        [a, b, c, d]⟩, ?_, ?_⟩
      · apply strictRefinementsFor_mem (by simp [fourPortModel]) hsub (by simp)
          (fun _ hv => hv) es (by simpa [mixedHullGraphs] using hes) hrequired
      · simpa only [hhull] using actual_hull_model_realized geom f hface
          (onHull [a, b, c, d] es) hs
    · exact exists_realized_large_hull_refinement geom f (fourPortModel [a, b, c, d])
        hboundary hface (by simp [fourPortModel]) hports
        (fourPortModel_endpoint_data a b c d) hstrict (by omega)

theorem strictRefinementTable_length (g : Incidence) (a : Assignment) :
    (strictRefinementTable g a).length = g.faces.length := by
  simp [strictRefinementTable]

theorem strictRefinementTable_getD (g : Incidence) (a : Assignment)
    (f : Fin g.faces.length) :
    (strictRefinementTable g a).getD f.val [] =
      strictRefinementsFor (g.faces.getD f.val []) (selectedModel (modelTable g) a f.val) := by
  unfold strictRefinementTable
  rw [List.getD_eq_getElem _ _ (by simpa using f.isLt)]
  simp

/-- Refine all faces at once while retaining actual omission geometry.
The refinement indices are constructed, not assumed by the caller. -/
theorem exists_realized_strict_refinement_assignment {g : Incidence}
    (geom : FaceGeometry g) (a : Assignment) (ha : a ∈ assignments g)
    (hboundary : ∀ f : Fin g.faces.length,
      SimplePolygonBoundary (g.faces.getD f.val []) (geom.vertex f))
    (hface : ∀ f, geom.region f ⊆ convexHull ℝ (faceVertices geom f : Set Plane))
    (hmodels : ∀ f : Fin g.faces.length,
      FaceModelRealized geom f (selectedModel (modelTable g) a f.val) ∧
      FaceModelHullExtreme geom f (selectedModel (modelTable g) a f.val) ∧
      FaceModelStrict geom f (selectedModel (modelTable g) a f.val)) :
    ∃ b ∈ assignmentsFor (strictRefinementTable g a), ∀ f : Fin g.faces.length,
      FaceModelRealized geom f (selectedModel (strictRefinementTable g a) b f.val) ∧
      FaceModelHullExtreme geom f (selectedModel (strictRefinementTable g a) b f.val) := by
  let P : Nat → Model → Prop := fun i m => ∀ hi : i < g.faces.length,
    FaceModelRealized geom ⟨i, hi⟩ m ∧ FaceModelHullExtreme geom ⟨i, hi⟩ m
  obtain ⟨b, hb, hP⟩ := exists_admissible_model_selection (strictRefinementTable g a) P (by
    intro i hi
    have hi' : i < g.faces.length := by simpa only [strictRefinementTable_length] using hi
    let f : Fin g.faces.length := ⟨i, hi'⟩
    obtain ⟨m, hm, hr, he⟩ := exists_realized_strict_refinement geom f
      (selectedModel (modelTable g) a i) (hboundary f) (hface f)
      (selectedModel_mem_modelsFor ha f) (hmodels f).1 (hmodels f).2.1 (hmodels f).2.2
    refine ⟨m, ?_, ?_⟩
    · change m ∈ (strictRefinementTable g a).getD f.val []
      rwa [strictRefinementTable_getD g a f]
    · intro hbound
      exact ⟨hr, he⟩)
  refine ⟨b, (mem_assignmentsFor _ _).mpr hb, ?_⟩
  intro f
  exact hP f.val (by simpa only [strictRefinementTable_length] using f.isLt) f.isLt

end Ununfoldability.Vertex.Minima

end
