module

public import Ununfoldability.Vertex.Minima.FanEdgeIncidence
public import Ununfoldability.Vertex.PolyhedralSurface
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Pairwise

@[expose] public section

noncomputable section

/-!
# Connectivity of the combinatorial fan subdivision

Inside a face the fan triangles form a chain. Triangles at a non-anchor
vertex all share the edge to the anchor; triangles at the anchor form the
whole chain. The original rotation system then joins these local paths
around each original vertex. Finally the connected original graph joins
all triangle stars. These are incidence arguments, with no assumed
triangulation or census membership. Uncompiled source draft.
-/

namespace Ununfoldability.Vertex.Minima

open TriangulationSearch Incidence

/-- A predicate constant across consecutive cyclic entries is constant on
the whole listed cycle. No orientation choice is needed. -/
theorem cycle_predicate_constant (cycle : List Nat) (P : Nat → Prop)
    (hstep : ∀ u ∈ cycle, ∀ v ∈ cycle,
      orderedPair u v ∈ boundaryEdges cycle → (P u ↔ P v))
    {u v : Nat} (hu : u ∈ cycle) (hv : v ∈ cycle) : P u ↔ P v := by
  have hindex : ∀ i, i < cycle.length → (P (cycle.getD i 0) ↔ P (cycle.getD 0 0)) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have hiprev : i < cycle.length := by omega
      have hedge : orderedPair (cycle.getD i 0) (cycle.getD (i + 1) 0) ∈ boundaryEdges cycle := by
        apply List.mem_map.mpr
        refine ⟨i, List.mem_range.mpr hiprev, ?_⟩
        rw [Nat.mod_eq_of_lt hi]
      exact (hstep _ (getD_mem_cycle cycle hiprev) _ (getD_mem_cycle cycle hi) hedge).symm.trans
        (ih hiprev)
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hu
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hv
  have hui : P u ↔ P (cycle.getD 0 0) := by
    simpa only [List.getD_eq_getElem cycle 0 i.isLt, ← List.get_eq_getElem, hi] using
      hindex i.val i.isLt
  have hvj : P v ↔ P (cycle.getD 0 0) := by
    simpa only [List.getD_eq_getElem cycle 0 j.isLt, ← List.get_eq_getElem, hj] using
      hindex j.val j.isLt
  exact hui.trans hvj.symm

namespace FanTriangulation

theorem chain_anchor (a : Nat) (rest : List Nat) {t : Triangle}
    (ht : t ∈ chain a rest) : a ∈ t := by
  revert t
  induction rest with
  | nil => simp [chain]
  | cons b rest ih =>
    intro t ht
    cases rest with
    | nil => simp [chain] at ht
    | cons c rest =>
      rcases List.mem_cons.mp ht with rfl | ht
      · simp
      · exact ih ht

private theorem chain_adjacent (a : Nat) (rest : List Nat) (hn : (a :: rest).Nodup) :
    (chain a rest).IsChain (fun s t => ∃ w, w ≠ a ∧ w ∈ s ∧ w ∈ t) := by
  revert hn
  induction rest with
  | nil => simp [chain]
  | cons b rest ih =>
    intro hn
    cases rest with
    | nil => simp [chain]
    | cons c rest =>
      obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hn
      have hn' : (a :: c :: rest).Nodup := List.nodup_cons.mpr
        ⟨fun h => ha (List.mem_cons_of_mem b h), hrest.tail⟩
      cases rest with
      | nil => simp [chain]
      | cons d rest =>
        change ({a, b, c} :: {a, c, d} :: chain a (d :: rest)).IsChain _
        rw [List.isChain_cons_cons]
        refine ⟨⟨c, ?_, by simp, by simp⟩, ih hn'⟩
        intro heq
        exact ha (by simp [heq])

private theorem predicate_iff_of_chain {α : Type*} (xs : List α) (P : α → Prop)
    (h : xs.IsChain (fun a b => P a ↔ P b)) {a b : α}
    (ha : a ∈ xs) (hb : b ∈ xs) : P a ↔ P b := by
  letI : IsTrans α (fun a b => P a ↔ P b) := ⟨fun _ _ _ hab hbc => hab.trans hbc⟩
  letI : Std.Symm (fun a b => P a ↔ P b) := ⟨fun _ _ hab => hab.symm⟩
  have hp := List.isChain_iff_pairwise.mp h
  by_cases hab : a = b
  · simpa only [hab]
  · exact hp.forall ha hb hab

/-- Any predicate constant across shared fan edges is constant on the
whole face fan. The shared edges can all be chosen to contain its anchor. -/
theorem chain_predicate_constant (a : Nat) (rest : List Nat) (hn : (a :: rest).Nodup)
    (P : Triangle → Prop)
    (hstep : ∀ s ∈ chain a rest, ∀ t ∈ chain a rest,
      (∃ w, w ≠ a ∧ w ∈ s ∧ w ∈ t) → (P s ↔ P t))
    {s t : Triangle} (hs : s ∈ chain a rest) (ht : t ∈ chain a rest) : P s ↔ P t := by
  apply predicate_iff_of_chain (chain a rest) P _ hs ht
  exact (chain_adjacent a rest hn).imp_of_mem_imp
    (fun s t hs ht hedge => hstep s hs t ht hedge)

/-- At a fixed original vertex, a face's incident fan triangles are
connected through edges containing that vertex. -/
theorem face_star_predicate_constant (cycle : List Nat) (hn : cycle.Nodup)
    (v : Nat) (P : Triangle → Prop)
    (hstep : ∀ s ∈ face cycle, ∀ t ∈ face cycle, v ∈ s → v ∈ t →
      (∃ w, w ≠ v ∧ w ∈ s ∧ w ∈ t) → (P s ↔ P t))
    {s t : Triangle} (hs : s ∈ face cycle) (ht : t ∈ face cycle)
    (hvs : v ∈ s) (hvt : v ∈ t) : P s ↔ P t := by
  cases cycle with
  | nil => simp [face, faceList] at hs
  | cons a rest =>
    have hs' : s ∈ chain a rest := List.mem_toFinset.mp hs
    have ht' : t ∈ chain a rest := List.mem_toFinset.mp ht
    by_cases hva : v = a
    · subst v
      apply chain_predicate_constant a rest hn P _ hs' ht'
      intro x hx y hy hw
      exact hstep x (List.mem_toFinset.mpr hx) y (List.mem_toFinset.mpr hy)
        (chain_anchor a rest hx) (chain_anchor a rest hy) hw
    · exact hstep s hs t ht hvs hvt
        ⟨a, Ne.symm hva, chain_anchor a rest hs', chain_anchor a rest ht'⟩

theorem face_boundary_triangle (cycle : List Nat) (hn : cycle.Nodup)
    (h3 : 3 ≤ cycle.length) (h9 : cycle.length ≤ 9) {u v : Nat}
    (hne : u ≠ v) (he : orderedPair u v ∈ boundaryEdges cycle) :
    ∃ t ∈ face cycle, u ∈ t ∧ v ∈ t := by
  have hb : 0 < (boundaryEdges cycle).count (orderedPair u v) := List.count_pos_iff.mpr he
  have hc : 0 < edgeCount (face cycle) (u, v) := by
    rcases edge_profile hn h3 h9 u v hne with h | h | h <;> omega
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hc
  obtain ⟨ht, hu, hv⟩ := Finset.mem_filter.mp ht
  exact ⟨t, ht, hu, hv⟩

theorem face_subset_complex (g : Incidence) (f : Fin g.faces.length) :
    face (g.faces.getD f.val []) ⊆ complex g := by
  intro t ht
  exact Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ f, ht⟩

theorem complex_triangle_bounded {g : Incidence} (hw : g.WellFormed)
    {t : Triangle} (ht : t ∈ complex g) {v : Nat} (hv : v ∈ t) : v < g.vertices := by
  obtain ⟨hsub, _⟩ := Finset.mem_powersetCard.mp (complex_subset_triangles hw ht)
  exact Finset.mem_range.mp (hsub hv)

/-- The original rotation system joins the fan paths around each vertex.
Thus a predicate constant across full edges through that vertex is constant
on every triangle containing the vertex. -/
theorem star_predicate_constant {g : Incidence} (hw : g.WellFormed)
    (h9 : g.vertices ≤ 9) {rotations : VertexRotations}
    (hr : IsRotationSystem g rotations) (v : Nat) (hv : v < g.vertices)
    (P : Triangle → Prop)
    (hstep : ∀ s ∈ complex g, ∀ t ∈ complex g, v ∈ s → v ∈ t →
      (∃ w, w ≠ v ∧ w ∈ s ∧ w ∈ t) → (P s ↔ P t))
    {s t : Triangle} (hs : s ∈ complex g) (ht : t ∈ complex g)
    (hvs : v ∈ s) (hvt : v ∈ t) : P s ↔ P t := by
  let rotation := rotations.getD v []
  have hr' : IsVertexRotation g v rotation := hr.2 v (List.mem_range.mpr hv)
  let Filled (f : Nat) : Prop := ∀ hf : f < g.faces.length,
    ∀ z ∈ face (g.faces.getD f []), v ∈ z → P z
  have hlocal (f : Fin g.faces.length) {x y : Triangle}
      (hx : x ∈ face (g.faces.getD f.val [])) (hy : y ∈ face (g.faces.getD f.val []))
      (hvx : v ∈ x) (hvy : v ∈ y) : P x ↔ P y := by
    apply face_star_predicate_constant _ (hw.cycle_at f).2.1 v P _ hx hy hvx hvy
    intro x hx y hy hvx hvy hedge
    exact hstep x (face_subset_complex g f hx) y (face_subset_complex g f hy) hvx hvy hedge
  have hadj : ∀ f ∈ rotation, ∀ k ∈ rotation,
      orderedPair f k ∈ boundaryEdges rotation → (Filled f ↔ Filled k) := by
    intro f hf k hk hedge
    by_cases hfk : f = k
    · simpa only [hfk]
    have hf' := hr'.mem_iff.mp hf
    have hk' := hr'.mem_iff.mp hk
    obtain ⟨w, hwv, hwne, hfw, hkw⟩ := (hr'.adjacency_iff hf hk hfk).mp hedge
    let ff : Fin g.faces.length := ⟨f, hf'.1⟩
    let kk : Fin g.faces.length := ⟨k, hk'.1⟩
    obtain ⟨x, hxf, hvx, hwx⟩ := face_boundary_triangle _ (hw.cycle_at ff).2.1
      (hw.cycle_at ff).1 ((hw.cycle_length_le_vertices ff).trans h9) hwne.symm hfw
    obtain ⟨y, hyk, hvy, hwy⟩ := face_boundary_triangle _ (hw.cycle_at kk).2.1
      (hw.cycle_at kk).1 ((hw.cycle_length_le_vertices kk).trans h9) hwne.symm hkw
    have hxy := hstep x (face_subset_complex g ff hxf) y (face_subset_complex g kk hyk)
      hvx hvy ⟨w, hwne, hwx, hwy⟩
    constructor
    · intro hfill hbound z hzk hvz
      exact (hlocal kk hyk hzk hvy hvz).mp (hxy.mp (hfill hf'.1 x hxf hvx))
    · intro hfill hbound z hzf hvz
      exact (hlocal ff hxf hzf hvx hvz).mp (hxy.mpr (hfill hk'.1 y hyk hvy))
  obtain ⟨f, _, hsf⟩ := Finset.mem_biUnion.mp hs
  obtain ⟨k, _, htk⟩ := Finset.mem_biUnion.mp ht
  have hfr : f.val ∈ rotation := hr'.mem_iff.mpr
    ⟨f.isLt, List.mem_toFinset.mp ((face_triangle _ (hw.cycle_at f).2.1 hsf).2 hvs)⟩
  have hkr : k.val ∈ rotation := hr'.mem_iff.mpr
    ⟨k.isLt, List.mem_toFinset.mp ((face_triangle _ (hw.cycle_at k).2.1 htk).2 hvt)⟩
  have hfilliff := cycle_predicate_constant rotation Filled hadj hfr hkr
  constructor
  · intro hps
    have hfill : Filled f.val := fun _ z hzf hvz => (hlocal f hsf hzf hvs hvz).mp hps
    exact hfilliff.mp hfill k.isLt t htk hvt
  · intro hpt
    have hfill : Filled k.val := fun _ z hzk hvz => (hlocal k htk hzk hvt hvz).mp hpt
    exact hfilliff.mpr hfill f.isLt s hsf hvs

/-- Only ordinary connectivity of the original graph is needed here. -/
def OriginalGraphConnected (g : Incidence) : Prop :=
  ∀ u, u < g.vertices → ∀ v, v < g.vertices →
    Relation.ReflTransGen (fun x y => orderedPair x y ∈ g.edges) u v

theorem originalGraphConnected_of_threeConnected {g : Incidence}
    (h : ThreeConnected g) : OriginalGraphConnected g := by
  intro u hu v hv
  have hp := h.2 ∅ (by simp) u hu (by simp) v hv (by simp)
  exact Relation.ReflTransGen.mono (fun _ _ hedge => hedge.2.2.2.2) u v hp

/-- The fan complex has a connected dual graph. Its proof uses the actual
original rotation system and original graph connectivity. -/
theorem dual_connected {g : Incidence} (hw : g.WellFormed) (h9 : g.vertices ≤ 9)
    {rotations : VertexRotations} (hr : IsRotationSystem g rotations)
    (hconnected : OriginalGraphConnected g) : DualConnected g.vertices (complex g) := by
  intro Q hQ hQnonempty hQne
  by_contra hnocross
  have hedge_const (u v : Nat) (huv : u ≠ v)
      {s t : Triangle} (hs : s ∈ complex g) (ht : t ∈ complex g)
      (hus : u ∈ s) (hvs : v ∈ s) (hut : u ∈ t) (hvt : v ∈ t) :
      s ∈ Q ↔ t ∈ Q := by
    let e := orderedPair u v
    have he : e ∈ allEdges g.vertices := by
      apply mem_allEdges.mpr
      have hu := complex_triangle_bounded hw hs hus
      have hv := complex_triangle_bounded hw hs hvs
      dsimp [e, orderedPair]
      omega
    have hend_s : e.1 ∈ s ∧ e.2 ∈ s := by
      dsimp [e, orderedPair]
      rcases le_total u v with h | h
      · simpa only [min_eq_left h, max_eq_right h] using And.intro hus hvs
      · simpa only [min_eq_right h, max_eq_left h] using And.intro hvs hus
    have hend_t : e.1 ∈ t ∧ e.2 ∈ t := by
      dsimp [e, orderedPair]
      rcases le_total u v with h | h
      · simpa only [min_eq_left h, max_eq_right h] using And.intro hut hvt
      · simpa only [min_eq_right h, max_eq_left h] using And.intro hvt hut
    constructor
    · intro hsq
      by_contra htq
      exact hnocross ⟨e, he, s, hsq, t, ht, htq, hend_s.1, hend_s.2, hend_t.1, hend_t.2⟩
    · intro htq
      by_contra hsq
      exact hnocross ⟨e, he, t, htq, s, hs, hsq, hend_t.1, hend_t.2, hend_s.1, hend_s.2⟩
  let FilledVertex (v : Nat) : Prop := ∀ t ∈ complex g, v ∈ t → t ∈ Q
  have hfill {v : Nat} {t : Triangle} (ht : t ∈ complex g) (hvt : v ∈ t)
      (htq : t ∈ Q) : FilledVertex v := by
    intro s hs hvs
    have heq := star_predicate_constant hw h9 hr v (complex_triangle_bounded hw ht hvt)
      (fun z => z ∈ Q) (fun x hx y hy hvx hvy ⟨w, hwv, hwx, hwy⟩ =>
        hedge_const v w hwv.symm hx hy hvx hwx hvy hwy) ht hs hvt hvs
    exact heq.mp htq
  have hprop {u v : Nat} (hu : FilledVertex u) (he : orderedPair u v ∈ g.edges) :
      FilledVertex v := by
    have hne : u ≠ v := by
      intro huv
      have hh := (hw.edge_endpoints he).1
      simp [orderedPair, huv] at hh
    obtain ⟨f, hef⟩ := hw.edge_on_face he
    obtain ⟨t, htf, hut, hvt⟩ := face_boundary_triangle _ (hw.cycle_at f).2.1
      (hw.cycle_at f).1 ((hw.cycle_length_le_vertices f).trans h9) hne hef
    have ht := face_subset_complex g f htf
    exact hfill ht hvt (hu t ht hut)
  obtain ⟨t₀, ht₀⟩ := hQnonempty
  have ht₀T := hQ ht₀
  have hcard := (Finset.mem_powersetCard.mp (complex_subset_triangles hw ht₀T)).2
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < t₀.card)
  have hv₀bound := complex_triangle_bounded hw ht₀T hv₀
  have hstart := hfill ht₀T hv₀ ht₀
  have hall (v : Nat) (hv : v < g.vertices) : FilledVertex v := by
    have hp := hconnected v₀ hv₀bound v hv
    clear hv
    induction hp with
    | refl => exact hstart
    | tail _ he ih => exact hprop ih he
  apply hQne
  apply Finset.Subset.antisymm hQ
  intro t ht
  have hcardt := (Finset.mem_powersetCard.mp (complex_subset_triangles hw ht)).2
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
  exact hall v (complex_triangle_bounded hw ht hv) t ht hv

end FanTriangulation

end Ununfoldability.Vertex.Minima

end
