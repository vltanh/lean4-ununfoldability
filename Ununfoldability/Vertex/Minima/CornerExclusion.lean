module

public import Ununfoldability.Vertex.CornerGeometry
public import Ununfoldability.Vertex.Minima.GeometricModel
public import Ununfoldability.Vertex.Minima.Incidence
public import Ununfoldability.Vertex.PolyhedralSurface

@[expose] public section

noncomputable section

/-!
# From the actual finite forced-corner test to geometric impossibility

For a conservative model, an omitted label forces the model to be triangular.
The model enumeration records every other original face label as omitted,
so the already proved omission inclusions place the entire intact region
inside that triangle. Nonempty actual interior forces noncollinearity.
The Boolean corner test then supplies exactly the cyclic neighbors required
by the actual polygon-region corner theorem.

No corner-soundness premise is added to the geometric model. Uncompiled.
-/

namespace Ununfoldability.Vertex.Minima

open Set

theorem forcedCorner_true_iff (cycle : List Nat) (m : Model) (v : Nat) :
    forcedCorner cycle m v = true ↔
      ∃ i < cycle.length, cycle.getD i 0 = v ∧ v ∈ m.omitted ∧
        cycle.getD ((i + cycle.length - 1) % cycle.length) 0 ∈ m.hull ∧
        cycle.getD ((i + 1) % cycle.length) 0 ∈ m.hull := by
  simp [forcedCorner, List.any_eq_true, and_assoc]

/-- In the conservative table every model with an actual omission is a
three-generator model; the four-port alternative never omits any label. -/
theorem model_with_omission_is_triangular {cycle : List Nat} {m : Model} {v : Nat}
    (hm : m ∈ modelsFor cycle) (hv : v ∈ m.omitted) :
    ∃ hull : List Nat, hull.Sublist cycle ∧ hull.length = 3 ∧
      m = triangularModel cycle hull := by
  unfold modelsFor at hm
  split_ifs at hm with hlen
  · have heq : m = triangularModel cycle cycle := by simpa using hm
    exact ⟨cycle, List.Sublist.refl _, hlen, heq⟩
  · rcases List.mem_append.mp hm with htri | hfour
    · obtain ⟨hull, hhull, heq⟩ := List.mem_map.mp htri
      obtain ⟨hsub, hsize⟩ := (mem_choose_iff cycle 3 hull).mp hhull
      exact ⟨hull, hsub, hsize, heq.symm⟩
    · obtain ⟨hull, _, heq⟩ := List.mem_map.mp hfour
      have hempty : m.omitted = [] := by rw [← heq]; rfl
      simp [hempty] at hv

private theorem noncollinear_of_positive_region_in_triangle
    {region : Set Plane} {a b c : Plane} (hne : (interior region).Nonempty)
    (hsub : region ⊆ convexHull ℝ ({a, b, c} : Set Plane)) :
    planarArea a b c ≠ 0 := by
  have hspan : affineSpan ℝ ({a, b, c} : Set Plane) = ⊤ :=
    affineSpan_eq_top_of_nonempty_interior (hne.mono (interior_mono hsub))
  obtain ⟨x, hx, y, hy, z, hz, harea⟩ :=
    exists_noncollinear_triple_of_affineSpan_eq_top hspan
  intro heq
  rcases hx with rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl <;>
        apply harea <;> dsimp [planarArea] at heq ⊢ <;> nlinarith

/-- The hull labels occur in their original boundary order, and the
omission list contains every original label outside that hull. This is
finite model data, independent of any geometric corner conclusion. -/
def CompleteHullModel (cycle : List Nat) (m : Model) : Prop :=
  m.hull.Sublist cycle ∧ m.omitted = cycle.filter (fun v => !m.hull.contains v)

instance (cycle : List Nat) (m : Model) : Decidable (CompleteHullModel cycle m) := by
  unfold CompleteHullModel
  infer_instance

/-- The actual stored forced-corner predicate yields a geometric corner
when the complete selected hull has three vertices. This formulation also
applies to refinements whose pair list differs from `triangularModel`. -/
theorem forcedCorner_triangularHullCorner_of_complete_triangle
    {g : Incidence} (geom : FaceGeometry g) (f : Fin g.faces.length)
    (P : PolygonRegion (g.faces.getD f.val []))
    (hregion : geom.region f = P.region)
    (hvertex : ∀ v, geom.vertex f v = P.vertex v)
    (m : Model)
    (hcomplete : CompleteHullModel (g.faces.getD f.val []) m)
    (hlen : m.hull.length = 3)
    (hreal : FaceModelRealized geom f m) (v : Nat)
    (hforced : forcedCorner (g.faces.getD f.val []) m v = true) :
    Nonempty (TriangularHullCorner P v) := by
  classical
  obtain ⟨i, hi, hiv, hvomit, haprev, hbnext⟩ :=
    (forcedCorner_true_iff _ m v).mp hforced
  let a := (g.faces.getD f.val []).getD
    ((i + (g.faces.getD f.val []).length - 1) % (g.faces.getD f.val []).length) 0
  let b := (g.faces.getD f.val []).getD
    ((i + 1) % (g.faces.getD f.val []).length) 0
  have hcorner : CycleCorner (g.faces.getD f.val []) v a b :=
    ⟨i, hi, hiv, rfl, rfl⟩
  have ha : a ∈ m.hull := haprev
  have hb : b ∈ m.hull := hbnext
  have hab : a ≠ b := hcorner.neighbor_distinct P.cycle_nodup P.cycle_length_ge_three
  have hcard : m.hull.toFinset.card = 3 := by
    rw [List.toFinset_card_of_nodup (P.cycle_nodup.sublist hcomplete.1), hlen]
  have hthird : ∃ c ∈ m.hull.toFinset, c ≠ a ∧ c ≠ b := by
    by_contra hn
    push_neg at hn
    have hsmall : m.hull.toFinset ⊆ ({a, b} : Finset Nat) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hxa : x = a
      · exact Or.inl hxa
      · exact Or.inr (hn x hx hxa)
    have hc := Finset.card_le_card hsmall
    rw [hcard] at hc
    have htwo : ({a, b} : Finset Nat).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨c, hc, hca, hcb⟩ := hthird
  have hthree : ({a, b, c} : Finset Nat) ⊆ m.hull.toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact List.mem_toFinset.mpr ha
    · exact List.mem_toFinset.mpr hb
    · exact hc
  have hset : m.hull.toFinset = {a, b, c} := by
    symm
    apply Finset.eq_of_subset_of_card_le hthree
    simp [hcard, hab, hca.symm, hcb.symm]
  have hvnot : v ∉ m.hull := (hreal.2.2 v hvomit).2.1
  have hvdistinct : v ≠ a ∧ v ≠ b ∧ v ≠ c := by
    refine ⟨?_, ?_, ?_⟩
    · intro heq; apply hvnot; simpa only [heq] using ha
    · intro heq; apply hvnot; simpa only [heq] using hb
    · intro heq; apply hvnot; simpa only [heq] using List.mem_toFinset.mp hc
  have hvertexfun : geom.vertex f = P.vertex := funext hvertex
  have hgenerators : P.vertex '' ((g.faces.getD f.val []).toFinset : Set Nat) ⊆
      convexHull ℝ (P.vertex '' (m.hull.toFinset : Set Nat)) := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxhull : x ∈ m.hull
    · exact subset_convexHull ℝ _ ⟨x, List.mem_toFinset.mpr hxhull, rfl⟩
    · have hxomit : x ∈ m.omitted := by
        have hxcycle := List.mem_toFinset.mp hx
        rw [hcomplete.2]
        exact List.mem_filter.mpr ⟨hxcycle, by simp [hxhull]⟩
      simpa only [hvertexfun] using (hreal.2.2 x hxomit).2.2
  have hfull : P.region ⊆ convexHull ℝ (P.vertex '' (m.hull.toFinset : Set Nat)) :=
    P.hull_containment.trans (convexHull_min hgenerators (convex_convexHull ℝ _))
  have hfull' : P.region ⊆ convexHull ℝ
      ({P.vertex a, P.vertex b, P.vertex c} : Set Plane) := by
    simpa only [hset, Finset.coe_insert, Finset.coe_singleton,
      Set.image_insert_eq, Set.image_singleton] using hfull
  exact ⟨{
    before := a
    after := b
    third := c
    neighbors := hcorner
    third_mem := hreal.2.1 c (List.mem_toFinset.mp hc)
    omitted := hvdistinct
    noncollinear := noncollinear_of_positive_region_in_triangle P.interior_nonempty hfull'
    hull_containment := hfull' }⟩

/-- The conservative triangular model is a complete three-vertex hull;
its particular pair list is irrelevant to the corner argument. -/
theorem forcedCorner_triangularHullCorner_of_triangle
    {g : Incidence} (geom : FaceGeometry g) (f : Fin g.faces.length)
    (P : PolygonRegion (g.faces.getD f.val []))
    (hregion : geom.region f = P.region)
    (hvertex : ∀ v, geom.vertex f v = P.vertex v)
    (m : Model)
    (htriangle : ∃ hull : List Nat, hull.Sublist (g.faces.getD f.val []) ∧
      hull.length = 3 ∧ m = triangularModel (g.faces.getD f.val []) hull)
    (hreal : FaceModelRealized geom f m) (v : Nat)
    (hforced : forcedCorner (g.faces.getD f.val []) m v = true) :
    Nonempty (TriangularHullCorner P v) := by
  obtain ⟨hull, hsub, hlen, rfl⟩ := htriangle
  exact forcedCorner_triangularHullCorner_of_complete_triangle geom f P hregion hvertex
    (triangularModel (g.faces.getD f.val []) hull) ⟨hsub, rfl⟩ hlen hreal v hforced

/-- Conservative model membership discharges the triangular shape
hypothesis of the more general refinement-compatible theorem. -/
theorem forcedCorner_triangularHullCorner
    {g : Incidence} (geom : FaceGeometry g) (f : Fin g.faces.length)
    (P : PolygonRegion (g.faces.getD f.val []))
    (hregion : geom.region f = P.region)
    (hvertex : ∀ v, geom.vertex f v = P.vertex v)
    (m : Model) (hm : m ∈ modelsFor (g.faces.getD f.val []))
    (hreal : FaceModelRealized geom f m) (v : Nat)
    (hforced : forcedCorner (g.faces.getD f.val []) m v = true) :
    Nonempty (TriangularHullCorner P v) := by
  have hvomit : v ∈ m.omitted := by
    obtain ⟨i, hi, hiv, hvomit, _, _⟩ := (forcedCorner_true_iff _ m v).mp hforced
    exact hvomit
  exact forcedCorner_triangularHullCorner_of_triangle geom f P hregion hvertex m
    (model_with_omission_is_triangular hm hvomit) hreal v hforced

theorem AdmissibleAssignment.selected_mem {table : List (List Model)} {a : Assignment}
    (ha : AdmissibleAssignment table a) (f : Nat) (hf : f < table.length) :
    selectedModel table a f ∈ table.getD f [] := by
  induction table generalizing a f with
  | nil => simp at hf
  | cons ms rest ih =>
    cases a with
    | nil => cases ha
    | cons j js =>
      cases f with
      | zero =>
        have hj : j < ms.length := ha.1
        change ms.getD j default ∈ ms
        rw [List.getD_eq_getElem ms default hj]
        exact List.getElem_mem hj
      | succ f =>
        have hf' : f < rest.length := by simpa using hf
        simpa [selectedModel] using ih ha.2 f hf'

theorem selectedModel_mem_modelsFor {g : Incidence} {a : Assignment}
    (ha : a ∈ assignments g) (f : Fin g.faces.length) :
    selectedModel (modelTable g) a f.val ∈ modelsFor (g.faces.getD f.val []) := by
  have h := ((mem_assignments g a).mp ha).selected_mem f.val (by
    simpa [modelTable] using f.isLt)
  simpa only [modelTable_getD] using h

private theorem boundaryEdge_reverse {cycle : List Nat} {v w : Nat}
    (h : boundaryEdge cycle v w = true) : boundaryEdge cycle w v = true := by
  obtain ⟨i, hi, hends⟩ := (boundaryEdge_true_iff cycle v w).mp h
  exact (boundaryEdge_true_iff cycle w v).mpr ⟨i, hi, hends.symm⟩

private theorem boundaryEdge_endpoints {cycle : List Nat} {v w : Nat}
    (h : boundaryEdge cycle v w = true) : v ∈ cycle ∧ w ∈ cycle := by
  obtain ⟨i, hi, hends⟩ := (boundaryEdge_true_iff cycle v w).mp h
  have hn : (i + 1) % cycle.length < cycle.length := Nat.mod_lt _ (by omega)
  have hv := polygon_getD_mem cycle i hi
  have hw := polygon_getD_mem cycle _ hn
  rcases hends with ⟨hiv, hnw⟩ | ⟨hiw, hnv⟩
  · exact ⟨hiv ▸ hv, hnw ▸ hw⟩
  · exact ⟨hnv ▸ hw, hiw ▸ hv⟩

private theorem boundaryEdge_mem_boundaryEdges {cycle : List Nat} {v w : Nat}
    (h : boundaryEdge cycle v w = true) : orderedPair v w ∈ Incidence.boundaryEdges cycle := by
  obtain ⟨i, hi, hends⟩ := (boundaryEdge_true_iff cycle v w).mp h
  apply List.mem_map.mpr
  refine ⟨i, List.mem_range.mpr hi, ?_⟩
  rcases hends with ⟨hiv, hnw⟩ | ⟨hiw, hnv⟩
  · simp only [hiv, hnw]
  · simp only [hiw, hnv, orderedPair, min_comm w v, max_comm w v]

private theorem boundaryEdge_mem_edges {g : Incidence} (hg : g.WellFormed)
    (f : Fin g.faces.length) {v w : Nat}
    (h : boundaryEdge (g.faces.getD f.val []) v w = true) : orderedPair v w ∈ g.edges := by
  apply hg.2.2.2.1
  apply List.mem_flatMap.mpr
  refine ⟨g.faces.getD f.val [], ?_, boundaryEdge_mem_boundaryEdges h⟩
  rw [List.getD_eq_getElem _ _ f.isLt]
  exact List.getElem_mem f.isLt

private theorem orderedPair_right_injective (v : Nat) :
    Function.Injective (orderedPair v) := by
  intro a b hab
  have hsum := congrArg (fun p : Pair => p.1 + p.2) hab
  simp only [orderedPair, min_add_max] at hsum
  omega

/-- At a cubic vertex, two pairs of distinct incident boundary edges share
an edge. This is a finite degree argument, independent of an embedding. -/
theorem common_neighbor_of_degree_three {g : Incidence} (hg : g.WellFormed)
    (v a b c d : Nat) (hdegree : degree g v = 3) (hab : a ≠ b) (hcd : c ≠ d)
    (ha : orderedPair v a ∈ g.edges) (hb : orderedPair v b ∈ g.edges)
    (hc : orderedPair v c ∈ g.edges) (hd : orderedPair v d ∈ g.edges) :
    a = c ∨ a = d ∨ b = c ∨ b = d := by
  classical
  by_contra hn
  push_neg at hn
  obtain ⟨hac, had, hbc, hbd⟩ := hn
  let incident := (g.edges.filter fun p => p.1 == v || p.2 == v).toFinset
  have hcard : incident.card = 3 := by
    dsimp [incident]
    rw [List.toFinset_card_of_nodup (hg.2.1.filter _)]
    exact hdegree
  have hmem (w : Nat) (hw : orderedPair v w ∈ g.edges) :
      orderedPair v w ∈ incident := by
    change orderedPair v w ∈ (g.edges.filter fun p => p.1 == v || p.2 == v).toFinset
    apply List.mem_toFinset.mpr
    apply List.mem_filter.mpr
    refine ⟨hw, ?_⟩
    by_cases hvw : v ≤ w
    · simp [orderedPair, min_eq_left hvw]
    · have hwv : w ≤ v := by omega
      simp [orderedPair, max_eq_left hwv]
  have hsub : ({a, b, c, d} : Finset Nat).image (orderedPair v) ⊆ incident := by
    intro e he
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h | h | h
    · exact h.symm ▸ hmem a ha
    · exact h.symm ▸ hmem b hb
    · exact h.symm ▸ hmem c hc
    · exact h.symm ▸ hmem d hd
  have hfour : (({a, b, c, d} : Finset Nat).image (orderedPair v)).card = 4 := by
    rw [Finset.card_image_of_injective _ (orderedPair_right_injective v)]
    simp [hab, hac, had, hbc, hbd, hcd]
  have hle := Finset.card_le_card hsub
  rw [hfour, hcard] at hle
  omega

private theorem commonVertices_toFinset (first second : List Nat) :
    (Incidence.commonVertices first second).toFinset = first.toFinset ∩ second.toFinset := by
  ext v
  simp [Incidence.commonVertices]

private theorem commonVertices_card_le_two (S : PolyhedralSurface)
    (f h : Fin S.incidence.faces.length) (hne : f ≠ h) :
    (Incidence.commonVertices (S.incidence.faces.getD f.val [])
      (S.incidence.faces.getD h.val [])).toFinset.card ≤ 2 := by
  by_cases hfh : f.val < h.val
  · exact (List.toFinset_card_le _).trans (S.incidence_wellFormed.face_pair f h hfh).1
  · have hhf : h.val < f.val := by
      have hvals : f.val ≠ h.val := fun heq => hne (Fin.ext heq)
      omega
    have hcard := (List.toFinset_card_le _).trans
      (S.incidence_wellFormed.face_pair h f hhf).1
    simpa only [commonVertices_toFinset, Finset.inter_comm] using hcard

/-- Exact common cells reduce the intersection of faces sharing a given
edge to that edge's closed spatial segment. -/
theorem surface_intersection_subset_common_edge (S : PolyhedralSurface)
    (f h : Fin S.incidence.faces.length) (hne : f ≠ h)
    (v w : Nat) (hvw : v ≠ w)
    (hvf : v ∈ S.incidence.faces.getD f.val [])
    (hwf : w ∈ S.incidence.faces.getD f.val [])
    (hvh : v ∈ S.incidence.faces.getD h.val [])
    (hwh : w ∈ S.incidence.faces.getD h.val []) :
    S.chart f '' (S.polygon f).region ∩ S.chart h '' (S.polygon h).region ⊆
      segment ℝ (S.point v) (S.point w) := by
  classical
  let common := (Incidence.commonVertices (S.incidence.faces.getD f.val [])
    (S.incidence.faces.getD h.val [])).toFinset
  have hsub : ({v, w} : Finset Nat) ⊆ common := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hvf, List.contains_iff_mem.mpr hvh⟩)
    · exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hwf, List.contains_iff_mem.mpr hwh⟩)
  have heq : common = {v, w} := by
    symm
    apply Finset.eq_of_subset_of_card_le hsub
    calc
      common.card ≤ 2 := commonVertices_card_le_two S f h hne
      _ = ({v, w} : Finset Nat).card := by simp [hvw]
  rw [S.pair_intersection f h hne]
  change convexHull ℝ (S.point '' (common : Set Nat)) ⊆ _
  rw [heq]
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
    Set.image_singleton, convexHull_pair]
  exact Subset.rfl

/-- A pair of actual triangular-hull corners on a common original edge is
excluded by the canonical embedded-surface model. -/
theorem surface_shared_triangular_corners_impossible (S : PolyhedralSurface)
    (f h : Fin S.incidence.faces.length) (hne : f ≠ h)
    (v w : Nat) (hwv : w ≠ v)
    (hf : TriangularHullCorner (S.polygon f) v)
    (hh : TriangularHullCorner (S.polygon h) v)
    (hef : boundaryEdge (S.incidence.faces.getD f.val []) v w = true)
    (heh : boundaryEdge (S.incidence.faces.getD h.val []) v w = true) : False := by
  obtain ⟨hvf, hwf⟩ := boundaryEdge_endpoints hef
  obtain ⟨hvh, hwh⟩ := boundaryEdge_endpoints heh
  have hpoints : S.point v ≠ S.point w := by
    intro heq
    apply hwv
    exact (S.point_injective
      (Finset.mem_range.mpr (S.face_labels_bounded f v hvf))
      (Finset.mem_range.mpr (S.face_labels_bounded f w hwf)) heq).symm
  exact shared_edge_triangle_hull_corners_impossible (S.polygon f) (S.polygon h)
    v w hwv hf hh hef heh (S.chart f) (S.chart h) (S.point v) (S.point w) hpoints
    (S.chart_vertex f v hvf) (S.chart_vertex f w hwf)
    (S.chart_vertex h v hvh) (S.chart_vertex h w hwh)
    (surface_intersection_subset_common_edge S f h hne v w hwv.symm hvf hwf hvh hwh)

/-- The shared-corner finite input with the two actual selected hulls
recorded as complete triangles. Larger hulls elsewhere in the assignment
are unrestricted. Every added condition is a decidable label-list fact. -/
def SharedTriangularCornerInput (g : Incidence) (table : List (List Model))
    (a : Assignment) : Prop :=
  ∃ v : Fin g.vertices, ∃ f h : Fin g.faces.length,
    f.val < h.val ∧
    forcedCorner (g.faces.getD f []) (selectedModel table a f) v = true ∧
    forcedCorner (g.faces.getD h []) (selectedModel table a h) v = true ∧
    CompleteHullModel (g.faces.getD f []) (selectedModel table a f) ∧
    (selectedModel table a f).hull.length = 3 ∧
    CompleteHullModel (g.faces.getD h []) (selectedModel table a h) ∧
    (selectedModel table a h).hull.length = 3 ∧
    ((g.faces.getD f []).filter (fun w => (g.faces.getD h []).contains w)).length = 2 ∧
    ∃ w : Fin g.vertices, w ≠ v ∧ orderedPair v w ∈ g.edges ∧
      boundaryEdge (g.faces.getD f []) v w = true ∧
      boundaryEdge (g.faces.getD h []) v w = true

instance (g : Incidence) (table : List (List Model)) (a : Assignment) :
    Decidable (SharedTriangularCornerInput g table a) := by
  unfold SharedTriangularCornerInput
  infer_instance

theorem SharedTriangularCornerInput.sharedCornerInput
    {g : Incidence} {table : List (List Model)} {a : Assignment}
    (h : SharedTriangularCornerInput g table a) : SharedCornerInput g table a := by
  obtain ⟨v, f, k, hfk, hf, hk, _, _, _, _, hcommon, hw⟩ := h
  exact ⟨v, f, k, hfk, hf, hk, hcommon, hw⟩

/-- A realized assignment on an actual embedded surface cannot satisfy
the triangular shared-corner certificate, including after refinement. -/
theorem surface_not_sharedTriangularCornerInput (S : PolyhedralSurface)
    (table : List (List Model)) (a : Assignment)
    (hreal : ∀ f : Fin S.incidence.faces.length,
      FaceModelRealized S.geometry f (selectedModel table a f.val)) :
    ¬ SharedTriangularCornerInput S.incidence table a := by
  rintro ⟨v, f, h, hfh, hf, hh, hfullf, hlenf, hfullh, hlenh,
    _, w, hwv, _, hef, heh⟩
  obtain ⟨cf⟩ := forcedCorner_triangularHullCorner_of_complete_triangle
    S.geometry f (S.polygon f) rfl (fun _ => rfl) _ hfullf hlenf (hreal f) v.val hf
  obtain ⟨ch⟩ := forcedCorner_triangularHullCorner_of_complete_triangle
    S.geometry h (S.polygon h) rfl (fun _ => rfl) _ hfullh hlenh (hreal h) v.val hh
  have hne : f ≠ h := by
    intro heq
    subst h
    exact (lt_irrefl _ hfh)
  have hval : w.val ≠ v.val := fun heq => hwv (Fin.ext heq)
  exact surface_shared_triangular_corners_impossible S f h hne v.val w.val
    hval cf ch hef heh

/-- The original cubic-corner checker is geometrically sound for actual
embedded polyhedral spheres and conservative realized assignments. No
cubic-exclusion premise, local rotation hypothesis, or angle witness is
assumed here. -/
theorem surface_not_cubicCornerExcluded (S : PolyhedralSurface) (a : Assignment)
    (ha : a ∈ assignments S.incidence)
    (hreal : ∀ f : Fin S.incidence.faces.length,
      FaceModelRealized S.geometry f (selectedModel (modelTable S.incidence) a f.val)) :
    ¬ CubicCornerExcluded S.incidence (modelTable S.incidence) a := by
  classical
  rintro ⟨v, hvdegree, hmany⟩
  let corners := (List.range S.incidence.faces.length).filter fun f =>
    forcedCorner (S.incidence.faces.getD f [])
      (selectedModel (modelTable S.incidence) a f) v.val
  have hnodup : corners.Nodup := (List.nodup_range).filter _
  have hcard : 1 < corners.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnodup]
    exact hmany
  obtain ⟨f, hf, h, hh, hfh⟩ := Finset.one_lt_card.mp hcard
  have hf' : f < S.incidence.faces.length ∧
      forcedCorner (S.incidence.faces.getD f [])
        (selectedModel (modelTable S.incidence) a f) v.val = true := by
    simpa [corners] using List.mem_toFinset.mp hf
  have hh' : h < S.incidence.faces.length ∧
      forcedCorner (S.incidence.faces.getD h [])
        (selectedModel (modelTable S.incidence) a h) v.val = true := by
    simpa [corners] using List.mem_toFinset.mp hh
  let fi : Fin S.incidence.faces.length := ⟨f, hf'.1⟩
  let hi : Fin S.incidence.faces.length := ⟨h, hh'.1⟩
  have hfi : fi ≠ hi := fun heq => hfh (congrArg Fin.val heq)
  obtain ⟨cf⟩ := forcedCorner_triangularHullCorner S.geometry fi (S.polygon fi)
    rfl (fun _ => rfl) _ (selectedModel_mem_modelsFor ha fi) (hreal fi) v.val hf'.2
  obtain ⟨ch⟩ := forcedCorner_triangularHullCorner S.geometry hi (S.polygon hi)
    rfl (fun _ => rfl) _ (selectedModel_mem_modelsFor ha hi) (hreal hi) v.val hh'.2
  have hfa := boundaryEdge_reverse cf.neighbors.preceding_edge
  have hfb := cf.neighbors.following_edge
  have hha := boundaryEdge_reverse ch.neighbors.preceding_edge
  have hhb := ch.neighbors.following_edge
  have hshare := common_neighbor_of_degree_three S.incidence_wellFormed v.val
    cf.before cf.after ch.before ch.after hvdegree
    (cf.neighbors.neighbor_distinct (S.polygon fi).cycle_nodup
      (S.polygon fi).cycle_length_ge_three)
    (ch.neighbors.neighbor_distinct (S.polygon hi).cycle_nodup
      (S.polygon hi).cycle_length_ge_three)
    (boundaryEdge_mem_edges S.incidence_wellFormed fi hfa)
    (boundaryEdge_mem_edges S.incidence_wellFormed fi hfb)
    (boundaryEdge_mem_edges S.incidence_wellFormed hi hha)
    (boundaryEdge_mem_edges S.incidence_wellFormed hi hhb)
  rcases hshare with heq | heq | heq | heq
  · exact surface_shared_triangular_corners_impossible S fi hi hfi v.val cf.before
      cf.omitted.1.symm cf ch hfa (by simpa only [heq] using hha)
  · exact surface_shared_triangular_corners_impossible S fi hi hfi v.val cf.before
      cf.omitted.1.symm cf ch hfa (by simpa only [heq] using hhb)
  · exact surface_shared_triangular_corners_impossible S fi hi hfi v.val cf.after
      cf.omitted.2.1.symm cf ch hfb (by simpa only [heq] using hha)
  · exact surface_shared_triangular_corners_impossible S fi hi hfi v.val cf.after
      cf.omitted.2.1.symm cf ch hfb (by simpa only [heq] using hhb)

end Ununfoldability.Vertex.Minima

end
