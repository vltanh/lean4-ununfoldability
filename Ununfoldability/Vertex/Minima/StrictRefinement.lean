module

public import Ununfoldability.Vertex.Minima.ResidualCertificate
public import Ununfoldability.Vertex.Minima.ModelCompleteness
public import Ununfoldability.Vertex.Noncrossing

@[expose] public section

/-!
# Refinement using the actual strict support graph

For hulls of size at least five, enumerate every cyclically compatible
support graph without isolated vertices. There is no prescribed number of
edges. The actual strict-antipodal graph is one such graph, so this avoids
the limiting argument used to select a maximal weak graph.
Four-point hulls use the four graphs of the two-normal quadrilateral proof.
The literal replay supplies a new noncrossing support trail or exactly an
old small-hull assignment for the existing geometric arguments.
Uncompiled draft.
-/

namespace Ununfoldability.Vertex.Minima

/-- Sublists in which every pair is compatible with each later pair.  The
enumeration discards an incompatible pair as soon as it is chosen. -/
def compatibleSublists : List Pair → List (List Pair)
  | [] => [[]]
  | e :: rest =>
    let tails := compatibleSublists rest
    tails ++ (tails.filter fun es => es.all (cyclicCompatible e)).map (e :: ·)

theorem mem_compatibleSublists {l es : List Pair} (hsub : es.Sublist l)
    (hcross : ∀ e ∈ es, ∀ q ∈ es, cyclicCompatible e q = true) :
    es ∈ compatibleSublists l := by
  induction l generalizing es with
  | nil =>
    rw [List.sublist_nil.mp hsub]
    simp [compatibleSublists]
  | cons a rest ih =>
    simp only [compatibleSublists, List.mem_append, List.mem_map, List.mem_filter]
    cases hsub with
    | cons _ h => exact Or.inl (ih h hcross)
    | cons_cons _ h =>
      refine Or.inr ⟨_, ⟨ih h fun e he q hq =>
        hcross e (List.mem_cons_of_mem _ he) q (List.mem_cons_of_mem _ hq), ?_⟩, rfl⟩
      exact List.all_eq_true.mpr fun q hq =>
        hcross a List.mem_cons_self q (List.mem_cons_of_mem _ hq)

def allCyclicSupportGraphs (n : Nat) : List (List Pair) :=
  (compatibleSublists (allPairs (List.range n))).filter fun es =>
    (List.range n).all (fun v => es.any fun e => e.1 == v || e.2 == v) &&
    es.all (fun e => es.all (cyclicCompatible e))

def mixedHullGraphs (n : Nat) : List (List Pair) :=
  if n = 4 then cyclicSupportGraphs n else allCyclicSupportGraphs n

def strictRefinementsFor (cycle : List Nat) (m : Model) : List Model :=
  if m.hull.length = 4 ∧ m.omitted = [] then
    ((List.range (cycle.length + 1)).drop 4).flatMap fun n =>
      ((choose n cycle).filter fun hull => m.hull.all (hull.contains ·)).flatMap fun hull =>
        ((mixedHullGraphs n).map (onHull hull)).filterMap fun pairs =>
          if m.pairs.all (pairs.contains ·) then
            some ⟨pairs, cycle.filter (fun v => !hull.contains v), hull⟩
          else none
  else [m]

def strictRefinementTable (g : Incidence) (original : Assignment) : List (List Model) :=
  (List.range g.faces.length).map fun f =>
    strictRefinementsFor (g.faces.getD f []) (selectedModel (modelTable g) original f)

theorem pair_sublist_range {a b n : Nat} (hab : a < b) (hbn : b < n) :
    [a, b].Sublist (List.range n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hb : b < n
    · exact (ih hb).trans (by rw [List.range_succ]; exact List.sublist_append_left _ _)
    · have hbeq : b = n := by omega
      subst b
      rw [List.range_succ]
      exact (List.singleton_sublist.mpr (List.mem_range.mpr hab)).append
        (List.Sublist.refl [n])

theorem orderedPair_mem_allPairs_range {u v n : Nat}
    (hu : u < n) (hv : v < n) (hne : u ≠ v) :
    orderedPair u v ∈ allPairs (List.range n) := by
  rcases lt_or_gt_of_ne hne with huv | hvu
  · exact List.mem_map.mpr ⟨[u, v],
      (mem_choose_iff _ 2 _).mpr ⟨pair_sublist_range huv hv, rfl⟩, rfl⟩
  · refine List.mem_map.mpr ⟨[v, u],
      (mem_choose_iff _ 2 _).mpr ⟨pair_sublist_range hvu hu, rfl⟩, ?_⟩
    simp [orderedPair, min_comm, max_comm]

theorem allPairs_range_endpoints {n : Nat} {e : Pair}
    (he : e ∈ allPairs (List.range n)) : e.1 < e.2 ∧ e.2 < n := by
  obtain ⟨ha, hb, hab⟩ := allPairs_endpoints (List.nodup_range (n := n)) he
  have hb' := List.mem_range.mp hb
  obtain ⟨pair, hpair, hmap⟩ := List.mem_map.mp he
  have hle : e.1 ≤ e.2 := by
    rw [← hmap]
    exact min_le_max
  exact ⟨lt_of_le_of_ne hle hab, hb'⟩

theorem allCyclicSupportGraphs_mem {n : Nat} {es : List Pair}
    (hsub : es.Sublist (allPairs (List.range n)))
    (hcover : ∀ v < n, ∃ e ∈ es, e.1 = v ∨ e.2 = v)
    (hcross : ∀ e ∈ es, ∀ q ∈ es, cyclicCompatible e q = true) :
    es ∈ allCyclicSupportGraphs n := by
  apply List.mem_filter.mpr
  refine ⟨mem_compatibleSublists hsub hcross, ?_⟩
  simp only [Bool.and_eq_true_iff, List.all_eq_true, List.mem_range,
    List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
  exact ⟨hcover, hcross⟩

/-- The filtered list contains all edges of the supplied actual relation. -/
theorem exists_allCyclicSupportGraph (n : Nat) (R : Nat → Nat → Prop)
    (hsymm : ∀ i j, R i j → R j i)
    (hneighbor : ∀ i < n, ∃ j < n, i ≠ j ∧ R i j)
    (hcompatible : ∀ e ∈ allPairs (List.range n),
      ∀ q ∈ allPairs (List.range n), R e.1 e.2 → R q.1 q.2 →
        cyclicCompatible e q = true) :
    ∃ es ∈ allCyclicSupportGraphs n,
      (∀ e ∈ es, R e.1 e.2) ∧
      ∀ i < n, ∀ j < n, i ≠ j → R i j → orderedPair i j ∈ es := by
  classical
  let es := (allPairs (List.range n)).filter fun e => R e.1 e.2
  have hmem {e : Pair} : e ∈ es ↔ e ∈ allPairs (List.range n) ∧ R e.1 e.2 := by
    simp only [es, List.mem_filter, decide_eq_true_eq]
  have hcontains (i : Nat) (hi : i < n) (j : Nat) (hj : j < n)
      (hne : i ≠ j) (hR : R i j) : orderedPair i j ∈ es := by
    refine hmem.mpr ⟨orderedPair_mem_allPairs_range hi hj hne, ?_⟩
    rcases le_total i j with hij | hji
    · simpa only [orderedPair, min_eq_left hij, max_eq_right hij] using hR
    · simpa only [orderedPair, min_eq_right hji, max_eq_left hji] using hsymm i j hR
  refine ⟨es, allCyclicSupportGraphs_mem List.filter_sublist ?_ ?_,
    fun e he => (hmem.mp he).2, hcontains⟩
  · intro i hi
    obtain ⟨j, hj, hne, hR⟩ := hneighbor i hi
    refine ⟨orderedPair i j, hcontains i hi j hj hne hR, ?_⟩
    rcases le_total i j with hij | hji
    · exact Or.inl (min_eq_left hij)
    · exact Or.inr (max_eq_left hji)
  · intro e he q hq
    exact hcompatible e (hmem.mp he).1 q (hmem.mp hq).1
      (hmem.mp he).2 (hmem.mp hq).2

theorem strictRefinementsFor_mem {cycle hull : List Nat} {m : Model}
    (hm : m.hull.length = 4 ∧ m.omitted = [])
    (hsub : hull.Sublist cycle) (hlen : 4 ≤ hull.length)
    (hports : ∀ v ∈ m.hull, v ∈ hull)
    (es : List Pair) (hes : es ∈ mixedHullGraphs hull.length)
    (hpairs : ∀ e ∈ m.pairs, e ∈ onHull hull es) :
    (⟨onHull hull es, cycle.filter (fun v => !hull.contains v), hull⟩ : Model) ∈
      strictRefinementsFor cycle m := by
  have hle := hsub.length_le
  have hindex : hull.length - 4 < ((List.range (cycle.length + 1)).drop 4).length := by
    simp only [List.length_drop, List.length_range]
    omega
  have hcount : hull.length ∈ (List.range (cycle.length + 1)).drop 4 := by
    have hmem := List.getElem_mem hindex
    have hadd : 4 + (hull.length - 4) = hull.length := by omega
    simpa only [List.getElem_drop, List.getElem_range, hadd] using hmem
  rw [strictRefinementsFor, if_pos hm]
  apply List.mem_flatMap.mpr
  refine ⟨hull.length, hcount, List.mem_flatMap.mpr ⟨hull, ?_, ?_⟩⟩
  · apply List.mem_filter.mpr
    refine ⟨(mem_choose_iff cycle hull.length hull).mpr ⟨hsub, rfl⟩, ?_⟩
    simpa only [List.all_eq_true, List.contains_iff_mem] using hports
  · have htest : m.pairs.all ((onHull hull es).contains ·) = true := by
      simpa only [List.all_eq_true, List.contains_iff_mem] using hpairs
    exact List.mem_filterMap.mpr ⟨onHull hull es,
      List.mem_map.mpr ⟨es, hes, rfl⟩, by simp only [htest, ↓reduceIte]⟩

theorem conservative_model_shape {cycle : List Nat} {m : Model}
    (hm : m ∈ modelsFor cycle) :
    (∃ hull, hull.Sublist cycle ∧ hull.length = 3 ∧ m = triangularModel cycle hull) ∨
    (∃ hull, hull.Sublist cycle ∧ hull.length = 4 ∧ m = fourPortModel hull) := by
  by_cases hc : cycle.length = 3
  · have heq : m = triangularModel cycle cycle := by simpa [modelsFor, hc] using hm
    exact Or.inl ⟨cycle, List.Sublist.refl _, hc, heq⟩
  · simp only [modelsFor, hc, ↓reduceIte, List.mem_append, List.mem_map] at hm
    rcases hm with ⟨hull, hh, heq⟩ | ⟨hull, hh, heq⟩
    · obtain ⟨hsub, hlen⟩ := (mem_choose_iff _ _ _).mp hh
      exact Or.inl ⟨hull, hsub, hlen, heq.symm⟩
    · obtain ⟨hsub, hlen⟩ := (mem_choose_iff _ _ _).mp hh
      exact Or.inr ⟨hull, hsub, hlen, heq.symm⟩

/-- Reuse of an old geometric case requires exact equality of every model,
including its pair labels, hull labels, and omitted vertices. -/
def SameSelectedModels (g : Incidence) (first second : List (List Model))
    (a b : Assignment) : Prop :=
  ∀ f : Fin g.faces.length, selectedModel first a f.val = selectedModel second b f.val

instance (g : Incidence) (first second : List (List Model)) (a b : Assignment) :
    Decidable (SameSelectedModels g first second a b) := by
  unfold SameSelectedModels
  infer_instance

def StrictResidualCovered (e : ResidualEntry) (rotations : VertexRotations)
    (trails : List Trail) (a : Assignment) : Prop :=
  (∃ t ∈ trails, IsNoncrossingSupportTrail e.incidence
      (strictRefinementTable e.incidence e.original) a rotations t) ∨
  (∃ b ∈ assignmentsFor (refinementTable e.incidence e.original),
    SameSelectedModels e.incidence (strictRefinementTable e.incidence e.original)
      (refinementTable e.incidence e.original) a b)

instance (e : ResidualEntry) (rotations : VertexRotations) (trails : List Trail)
    (a : Assignment) : Decidable (StrictResidualCovered e rotations trails a) := by
  unfold StrictResidualCovered IsNoncrossingSupportTrail NoninterlacingTrail
    LocalNoninterlacing IsRotationSystem
  infer_instance

end Ununfoldability.Vertex.Minima
