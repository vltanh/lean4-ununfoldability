module

public import Ununfoldability.Vertex.PolygonArcs
public import Ununfoldability.Vertex.RectangleCrossing
public import Ununfoldability.Vertex.Minima.GeometricModel

@[expose] public section

noncomputable section

/-!
# Strict support pairs alternate on an actual simple polygon

The planar crossing proof is applied to actual disjoint boundary arcs.
Two strict supporting functionals give injective plane coordinates: the
image of a third strict extremum lies strictly above the line segment
joining the first pair. Thus a crossing in support coordinates is an
actual geometric crossing, forbidden by the original simple boundary.

This proves the cyclic support fact needed by the conservative model
selection directly, without assuming a full convex-hull-order theorem.
Uncompiled draft.
-/

namespace Ununfoldability.Vertex

open Set unitInterval

private theorem functional_coordinate_formula (L : StrongDual ℝ Plane) (p : Plane) :
    L p = L (1, 0) * p.1 + L (0, 1) * p.2 := by
  have hp : p = p.1 • ((1, 0) : Plane) + p.2 • ((0, 1) : Plane) := by
    ext <;> simp
  calc
    L p = L (p.1 • ((1, 0) : Plane) + p.2 • ((0, 1) : Plane)) := congrArg L hp
    _ = L (1, 0) * p.1 + L (0, 1) * p.2 := by
      rw [map_add, map_smul, map_smul]
      change p.1 * L (1, 0) + p.2 * L (0, 1) = _
      ring

/-- The two strict-support coordinates are independent when a third
support extremum lies above the first pair and between their first
coordinates. An explicit determinant proves injectivity. -/
theorem support_coordinates_injective (L M : StrongDual ℝ Plane)
    (a b c : Plane) (hbc : L b < L c) (hca : L c < L a)
    (hac : M a < M c) (hbc' : M b < M c) :
    Function.Injective (fun p : Plane => (L p, M p)) := by
  let det := L (1, 0) * M (0, 1) - L (0, 1) * M (1, 0)
  have harea : 0 < planarArea (L b, M b) (L a, M a) (L c, M c) := by
    have hpos := add_pos
      (mul_pos (sub_pos.mpr hca) (sub_pos.mpr hbc'))
      (mul_pos (sub_pos.mpr hbc) (sub_pos.mpr hac))
    have heq : planarArea (L b, M b) (L a, M a) (L c, M c) =
        (L a - L c) * (M c - M b) + (L c - L b) * (M c - M a) := by
      dsimp [planarArea]
      ring
    rwa [heq]
  have hfactor : planarArea (L b, M b) (L a, M a) (L c, M c) =
      det * planarArea b a c := by
    rw [functional_coordinate_formula L b, functional_coordinate_formula M b,
      functional_coordinate_formula L a, functional_coordinate_formula M a,
      functional_coordinate_formula L c, functional_coordinate_formula M c]
    dsimp [det, planarArea]
    ring
  have hdet : det ≠ 0 := by
    intro hzero
    rw [hfactor, hzero, zero_mul] at harea
    exact (lt_irrefl 0) harea
  intro p q hpq
  have hL : L p = L q := congrArg Prod.fst hpq
  have hM : M p = M q := congrArg Prod.snd hpq
  have hx : det * (p.1 - q.1) = 0 := by
    calc
      det * (p.1 - q.1) = M (0, 1) * (L p - L q) - L (0, 1) * (M p - M q) := by
        rw [functional_coordinate_formula L p, functional_coordinate_formula L q,
          functional_coordinate_formula M p, functional_coordinate_formula M q]
        dsimp [det]
        ring
      _ = 0 := by rw [hL, hM]; ring
  have hy : det * (p.2 - q.2) = 0 := by
    calc
      det * (p.2 - q.2) = L (1, 0) * (M p - M q) - M (1, 0) * (L p - L q) := by
        rw [functional_coordinate_formula L p, functional_coordinate_formula L q,
          functional_coordinate_formula M p, functional_coordinate_formula M q]
        dsimp [det]
        ring
      _ = 0 := by rw [hL, hM]; ring
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hdet))
    (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hdet))

private theorem strict_bounds_on_boundary_patch
    {cycle : List Nat} {point : Nat → Plane}
    (h : SimplePolygonBoundary cycle point) (vertices : Set Plane)
    (hvertices : ∀ i < cycle.length, polygonVertexAt cycle point i ∈ vertices)
    (a b : Nat) (ha : a < cycle.length) (hb : b < cycle.length)
    (L : StrongDual ℝ Plane)
    (hmax : ∀ p ∈ convexHull ℝ vertices, p ≠ polygonVertexAt cycle point a →
      L p < L (polygonVertexAt cycle point a))
    (hmin : ∀ p ∈ convexHull ℝ vertices, p ≠ polygonVertexAt cycle point b →
      L (polygonVertexAt cycle point b) < L p)
    (K : Set Nat) (haK : a ∉ K) (hbK : b ∉ K) :
    ∀ p ∈ indexedBoundaryPatch cycle point K,
      L (polygonVertexAt cycle point b) < L p ∧ L p < L (polygonVertexAt cycle point a) := by
  change indexedBoundaryPatch cycle point K ⊆
    {p | L (polygonVertexAt cycle point b) < L p ∧ L p < L (polygonVertexAt cycle point a)}
  apply indexedBoundaryPatch_subset_of_convex cycle point K
    ((convex_Ioo (L (polygonVertexAt cycle point b))
      (L (polygonVertexAt cycle point a))).linear_preimage L.toLinearMap)
  intro i hi hiK
  have hneA : polygonVertexAt cycle point i ≠ polygonVertexAt cycle point a := by
    intro heq
    have hia := h.index_vertex_injective hi ha heq
    exact haK (by simpa only [hia] using hiK)
  have hneB : polygonVertexAt cycle point i ≠ polygonVertexAt cycle point b := by
    intro heq
    have hib := h.index_vertex_injective hi hb heq
    exact hbK (by simpa only [hib] using hiK)
  exact ⟨hmin _ (subset_convexHull ℝ vertices (hvertices i hi)) hneB,
    hmax _ (subset_convexHull ℝ vertices (hvertices i hi)) hneA⟩

private theorem strict_pairs_cannot_join_disjoint_patches
    {cycle : List Nat} {point : Nat → Plane}
    (h : SimplePolygonBoundary cycle point) (vertices : Set Plane)
    (hvertices : ∀ i < cycle.length, polygonVertexAt cycle point i ∈ vertices)
    (K Q : Set Nat) (hKQ : Disjoint K Q)
    (a b c d : Nat) (ha : a < cycle.length) (hb : b < cycle.length)
    (hc : c < cycle.length) (hd : d < cycle.length)
    (haK : a ∈ K) (hbK : b ∈ K) (hcQ : c ∈ Q) (hdQ : d ∈ Q)
    (hp : JoinedIn (indexedBoundaryPatch cycle point K)
      (polygonVertexAt cycle point b) (polygonVertexAt cycle point a))
    (hq : JoinedIn (indexedBoundaryPatch cycle point Q)
      (polygonVertexAt cycle point d) (polygonVertexAt cycle point c))
    (hab : StrictAntipodalPair vertices (polygonVertexAt cycle point a)
      (polygonVertexAt cycle point b))
    (hcd : StrictAntipodalPair vertices (polygonVertexAt cycle point c)
      (polygonVertexAt cycle point d)) : False := by
  obtain ⟨_, _, _, L, _, hLmax, hLmin⟩ := hab
  obtain ⟨_, _, _, M, _, hMmax, hMmin⟩ := hcd
  have hnotQ (i : Nat) (hiK : i ∈ K) : i ∉ Q :=
    fun hiQ => Set.disjoint_left.mp hKQ hiK hiQ
  have hnotK (i : Nat) (hiQ : i ∈ Q) : i ∉ K :=
    fun hiK => Set.disjoint_left.mp hKQ hiK hiQ
  have hL := strict_bounds_on_boundary_patch h vertices hvertices a b ha hb
    L hLmax hLmin Q (hnotQ a haK) (hnotQ b hbK)
  have hM := strict_bounds_on_boundary_patch h vertices hvertices c d hc hd
    M hMmax hMmin K (hnotK c hcQ) (hnotK d hdQ)
  have hLc := hL _ hq.target_mem
  have hMa := (hM _ hp.target_mem).2
  have hMb := (hM _ hp.source_mem).2
  have hinj := support_coordinates_injective L M _ _ _ hLc.1 hLc.2 hMa hMb
  obtain ⟨p, hp⟩ := hp
  obtain ⟨q, hq⟩ := hq
  let P : C(I, Plane) := {
    toFun := fun t => (L (p t), M (p t))
    continuous_toFun := by fun_prop }
  let R : C(I, Plane) := {
    toFun := fun t => (L (q t), M (q t))
    continuous_toFun := by fun_prop }
  obtain ⟨z, ⟨s, hs⟩, ⟨t, ht⟩⟩ := continuous_arcs_cross_of_opposite_strict_supports P R
    (fun t => by simpa only [P, R, ContinuousMap.coe_mk, Path.source] using (hL _ (hq t)).1)
    (fun t => by simpa only [P, R, ContinuousMap.coe_mk, Path.target] using (hL _ (hq t)).2)
    (fun s => by simpa only [P, R, ContinuousMap.coe_mk, Path.source] using (hM _ (hp s)).1)
    (fun s => by simpa only [P, R, ContinuousMap.coe_mk, Path.target] using (hM _ (hp s)).2)
  have heq : p s = q t := hinj (hs.trans ht.symm)
  exact Set.disjoint_left.mp (h.indexed_patches_disjoint hKQ) (hp s)
    (by simpa only [heq] using hq t)

/-- Both nonalternating pairings on four increasing original boundary
indices would join opposite strict supports by disjoint actual arcs. -/
theorem strict_pairs_not_adjacent_on_simple_boundary_indices
    {cycle : List Nat} {point : Nat → Plane}
    (h : SimplePolygonBoundary cycle point) (vertices : Set Plane)
    (hvertices : ∀ i < cycle.length, polygonVertexAt cycle point i ∈ vertices)
    (i j k l : Nat) (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hl : l < cycle.length) :
    ¬ (StrictAntipodalPair vertices (polygonVertexAt cycle point i)
        (polygonVertexAt cycle point j) ∧
      StrictAntipodalPair vertices (polygonVertexAt cycle point k)
        (polygonVertexAt cycle point l)) ∧
    ¬ (StrictAntipodalPair vertices (polygonVertexAt cycle point i)
        (polygonVertexAt cycle point l) ∧
      StrictAntipodalPair vertices (polygonVertexAt cycle point j)
        (polygonVertexAt cycle point k)) := by
  have hi : i < cycle.length := by omega
  have hj : j < cycle.length := by omega
  have hk : k < cycle.length := by omega
  have hijsum : i + (j - i) = j := by omega
  have hklsum : k + (l - k) = l := by omega
  have hjksum : j + (k - j) = k := by omega
  constructor
  · rintro ⟨hp, hq⟩
    let K : Set Nat := Set.Icc i j
    let Q : Set Nat := Set.Icc k l
    have hdisjoint : Disjoint K Q := by
      apply Set.disjoint_left.mpr
      intro t htK htQ
      change i ≤ t ∧ t ≤ j at htK
      change k ≤ t ∧ t ≤ l at htQ
      omega
    have hP := (polygonChain_pathConnected (polygonVertexAt cycle point) i (j - i)).joinedIn
      (polygonVertexAt cycle point j)
      (by simpa only [hijsum] using polygonChain_end (polygonVertexAt cycle point) i (j - i))
      (polygonVertexAt cycle point i) (polygonChain_start _ _ _)
    have hP' := hP.mono (polygonChain_subset_patch cycle point K i (j - i)
      (by omega) (fun t hti htj => by change i ≤ t ∧ t ≤ j; omega))
    have hQ := (polygonChain_pathConnected (polygonVertexAt cycle point) k (l - k)).joinedIn
      (polygonVertexAt cycle point l)
      (by simpa only [hklsum] using polygonChain_end (polygonVertexAt cycle point) k (l - k))
      (polygonVertexAt cycle point k) (polygonChain_start _ _ _)
    have hQ' := hQ.mono (polygonChain_subset_patch cycle point Q k (l - k)
      (by omega) (fun t htk htl => by change k ≤ t ∧ t ≤ l; omega))
    exact strict_pairs_cannot_join_disjoint_patches h vertices hvertices K Q hdisjoint
      i j k l hi hj hk hl ⟨le_rfl, hij.le⟩ ⟨hij.le, le_rfl⟩
      ⟨le_rfl, hkl.le⟩ ⟨hkl.le, le_rfl⟩ hP' hQ' hp hq
  · rintro ⟨hp, hq⟩
    let K : Set Nat := {t | t ≤ i ∨ l ≤ t}
    let Q : Set Nat := Set.Icc j k
    have hdisjoint : Disjoint K Q := by
      apply Set.disjoint_left.mpr
      intro t htK htQ
      change t ≤ i ∨ l ≤ t at htK
      change j ≤ t ∧ t ≤ k at htQ
      omega
    have hP := (polygonWrap_pathConnected cycle point i l hl).joinedIn
      (polygonVertexAt cycle point l) (polygonWrap_start cycle point i l)
      (polygonVertexAt cycle point i) (polygonWrap_end cycle point i l)
    have hP' := hP.mono (polygonWrap_subset_patch cycle point K i l hi hl
      (fun t _ ht => ht))
    have hQ := (polygonChain_pathConnected (polygonVertexAt cycle point) j (k - j)).joinedIn
      (polygonVertexAt cycle point k)
      (by simpa only [hjksum] using polygonChain_end (polygonVertexAt cycle point) j (k - j))
      (polygonVertexAt cycle point j) (polygonChain_start _ _ _)
    have hQ' := hQ.mono (polygonChain_subset_patch cycle point Q j (k - j)
      (by omega) (fun t htj htk => by change j ≤ t ∧ t ≤ k; omega))
    exact strict_pairs_cannot_join_disjoint_patches h vertices hvertices K Q hdisjoint
      i l j k hi hl hj hk (Or.inl le_rfl) (Or.inr le_rfl)
      ⟨le_rfl, hjk.le⟩ ⟨hjk.le, le_rfl⟩ hP' hQ' hp hq

/-- A four-label boundary subsequence admits only its diagonal strict
pairing. Increasing index witnesses come from the exact sublist embedding. -/
theorem strict_pairs_not_adjacent_on_simple_boundary
    {cycle : List Nat} {point : Nat → Plane}
    (h : SimplePolygonBoundary cycle point) (vertices : Set Plane)
    (hvertices : ∀ i < cycle.length, polygonVertexAt cycle point i ∈ vertices)
    (a b c d : Nat) (horder : [a, b, c, d].Sublist cycle) :
    ¬ (StrictAntipodalPair vertices (point a) (point b) ∧
      StrictAntipodalPair vertices (point c) (point d)) ∧
    ¬ (StrictAntipodalPair vertices (point a) (point d) ∧
      StrictAntipodalPair vertices (point b) (point c)) := by
  obtain ⟨e, he⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp horder
  let i := (e (0 : Fin 4)).val
  let j := (e (1 : Fin 4)).val
  let k := (e (2 : Fin 4)).val
  let l := (e (3 : Fin 4)).val
  have hij : i < j := e.strictMono (by decide : (0 : Fin 4) < 1)
  have hjk : j < k := e.strictMono (by decide : (1 : Fin 4) < 2)
  have hkl : k < l := e.strictMono (by decide : (2 : Fin 4) < 3)
  have hl : l < cycle.length := (e (3 : Fin 4)).isLt
  have hia : cycle.getD i 0 = a :=
    (List.getD_eq_get cycle 0 (e (0 : Fin 4))).trans (by simpa using (he (0 : Fin 4)).symm)
  have hjb : cycle.getD j 0 = b :=
    (List.getD_eq_get cycle 0 (e (1 : Fin 4))).trans (by simpa using (he (1 : Fin 4)).symm)
  have hkc : cycle.getD k 0 = c :=
    (List.getD_eq_get cycle 0 (e (2 : Fin 4))).trans (by simpa using (he (2 : Fin 4)).symm)
  have hld : cycle.getD l 0 = d :=
    (List.getD_eq_get cycle 0 (e (3 : Fin 4))).trans (by simpa using (he (3 : Fin 4)).symm)
  simpa only [polygonVertexAt, hia, hjb, hkc, hld] using
    strict_pairs_not_adjacent_on_simple_boundary_indices h vertices hvertices
      i j k l hij hjk hkl hl

namespace Minima

/-- The actual simple original boundary supplies the previously separate
strict-antipodal alternation hypothesis. Every continuous arc and every
support coordinate is constructed by the preceding proofs. -/
theorem antipodalPairsAlternate_of_simpleBoundary
    {g : Incidence} (geom : FaceGeometry g) (f : Fin g.faces.length)
    (hboundary : SimplePolygonBoundary (g.faces.getD f.val []) (geom.vertex f)) :
    AntipodalPairsAlternate geom f := by
  classical
  intro a ha b hb c hc d hd hp hq hac had hbc hbd
  have hab : a ≠ b := fun h => hp.2.2.1 (congrArg (geom.vertex f) h)
  have hcd : c ≠ d := fun h => hq.2.2.1 (congrArg (geom.vertex f) h)
  let labels : Finset Nat := {a, b, c, d}
  have hlabelsub : ∀ v ∈ labels, v ∈ g.faces.getD f.val [] := by
    intro v hv
    simp only [labels, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have hcard : labels.card = 4 := by
    simp [labels, hab, hac, had, hbc, hbd, hcd]
  have hlength : (hullInCycle (g.faces.getD f.val []) labels).length = 4 :=
    (hullInCycle_length _ labels hboundary.cycle_nodup hlabelsub).trans hcard
  obtain ⟨w, x, y, z, horder⟩ := List.length_eq_four.mp hlength
  have hsub : [w, x, y, z].Sublist (g.faces.getD f.val []) := by
    rw [← horder]
    exact List.filter_sublist
  have hset : [w, x, y, z].toFinset = labels := by
    rw [← horder]
    exact hullInCycle_toFinset _ labels hlabelsub
  have hmember (v : Nat) : v ∈ [w, x, y, z] ↔ v ∈ labels := by
    rw [← hset, List.mem_toFinset]
  have hquadNodup : [w, x, y, z].Nodup := hboundary.cycle_nodup.sublist hsub
  have hnot := strict_pairs_not_adjacent_on_simple_boundary hboundary
    (faceVertices geom f : Set Plane) (fun i hi =>
      (mem_faceVertices geom f _).mpr
        ⟨(g.faces.getD f.val []).getD i 0, polygon_getD_mem _ i hi, rfl⟩)
    w x y z hsub
  have hoptions (v : Nat) (hv : v ∈ [w, x, y, z]) :
      v = a ∨ v = b ∨ v = c ∨ v = d := by
    simpa only [labels, Finset.mem_insert, Finset.mem_singleton] using (hmember v).mp hv
  have hw := hoptions w (by simp)
  have hx := hoptions x (by simp)
  have hy := hoptions y (by simp)
  have hz := hoptions z (by simp)
  have hp' := hp.symm
  have hq' := hq.symm
  refine ⟨w, x, y, z, hsub, ?_⟩
  rcases hw with rfl | rfl | rfl | rfl <;>
    rcases hx with rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl | rfl <;>
          simp_all [List.nodup_cons, orderedPair, min_comm, max_comm]

/-- The geometric model assignment is selected from actual simple face
boundaries, retaining both omission semantics and actual extreme ports. -/
theorem exists_realized_extreme_assignment_of_simple_boundaries {g : Incidence}
    (geom : FaceGeometry g)
    (hboundary : ∀ f : Fin g.faces.length,
      SimplePolygonBoundary (g.faces.getD f.val []) (geom.vertex f))
    (hface : ∀ f, geom.region f ⊆ convexHull ℝ (faceVertices geom f : Set Plane)) :
    ∃ a ∈ assignments g, ∀ f : Fin g.faces.length,
      FaceModelRealized geom f (selectedModel (modelTable g) a f.val) ∧
        FaceModelHullExtreme geom f (selectedModel (modelTable g) a f.val) :=
  exists_realized_extreme_assignment_of_alternating_faces geom
    (fun f => (hboundary f).cycle_nodup) hface
    (fun f => antipodalPairsAlternate_of_simpleBoundary geom f (hboundary f))

/-- The simple-boundary bridge also retains all original strict support
pairs, so later hull refinements can extend those exact selected pairs. -/
theorem exists_realized_strict_assignment_of_simple_boundaries {g : Incidence}
    (geom : FaceGeometry g)
    (hboundary : ∀ f : Fin g.faces.length,
      SimplePolygonBoundary (g.faces.getD f.val []) (geom.vertex f))
    (hface : ∀ f, geom.region f ⊆ convexHull ℝ (faceVertices geom f : Set Plane)) :
    ∃ a ∈ assignments g, ∀ f : Fin g.faces.length,
      FaceModelRealized geom f (selectedModel (modelTable g) a f.val) ∧
        FaceModelHullExtreme geom f (selectedModel (modelTable g) a f.val) ∧
        FaceModelStrict geom f (selectedModel (modelTable g) a f.val) :=
  exists_realized_strict_assignment_of_alternating_faces geom
    (fun f => (hboundary f).cycle_nodup) hface
    (fun f => antipodalPairsAlternate_of_simpleBoundary geom f (hboundary f))

end Minima

end Ununfoldability.Vertex

end
