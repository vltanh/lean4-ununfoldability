module

public import Ununfoldability.Vertex.PolygonSupport
public import Ununfoldability.Vertex.TrailPlacement
public import Ununfoldability.Vertex.Minima.ModelCompleteness
public import Ununfoldability.Vertex.Minima.HullExclusion
public import Mathlib.Data.List.GetD

@[expose] public section

noncomputable section

/-!
# Selecting certificate models from actual planar face geometry

Strict antipodal functionals now give the coordinate support witnesses used
by `FaceGeometry`. A triangular actual hull gives an enumerated model without
assuming its model index. A four-port witness in the original boundary order
also gives an enumerated model. Finally, individual geometric models are
assembled into an admissible assignment for the original certificate table.
The strengthened selection also preserves the actual hull inclusions of
omitted vertices. Affine face charts transfer those inclusions to spatial
coordinates, so full affine span rules out the checker's `HullExcluded`
branch for the constructed assignment.

The simple-polygon theorem placing two disjoint strict antipodal pairs in
alternating boundary order is not proved here. The final theorem exposes
that precise cyclic-order input explicitly. No realization or unfolding
conclusion is built into a definition of a face.

This file is an uncompiled proof draft.
-/

namespace Ununfoldability.Vertex

/-- Strict supporting extrema are actual extreme points of the full hull. -/
theorem StrictAntipodalPair.endpoints_extreme
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {a b : E} (h : StrictAntipodalPair s a b) :
    a ∈ (convexHull ℝ s).extremePoints ℝ ∧
      b ∈ (convexHull ℝ s).extremePoints ℝ := by
  obtain ⟨ha, hb, _, L, _, hmax, hmin⟩ := h
  exact ⟨mem_extremePoints_of_strict_maximum (subset_convexHull ℝ s ha) L hmax,
    mem_extremePoints_of_strict_minimum (subset_convexHull ℝ s hb) L hmin⟩

namespace Minima

open Set

/-- A continuous linear functional on the plane has the coordinate form
required by the support-strip construction. -/
theorem geometricSupportPair_of_functional {g : Incidence}
    (geom : FaceGeometry g) (f : Fin g.faces.length) (u v : Nat)
    (L : StrongDual ℝ Plane) (hL : L ≠ 0)
    (hmin : ∀ p ∈ geom.region f, L (geom.vertex f u) ≤ L p)
    (hmax : ∀ p ∈ geom.region f, L p ≤ L (geom.vertex f v)) :
    GeometricSupportPair geom f u v := by
  let d : Plane := (L (1, 0), L (0, 1))
  have hrepr (p : Plane) : L p = d.1 * p.1 + d.2 * p.2 := by
    have hp : p = p.1 • ((1, 0) : Plane) + p.2 • ((0, 1) : Plane) := by
      ext <;> simp
    calc
      L p = L (p.1 • ((1, 0) : Plane) + p.2 • ((0, 1) : Plane)) := congrArg L hp
      _ = d.1 * p.1 + d.2 * p.2 := by
        rw [map_add, map_smul, map_smul]
        change p.1 * d.1 + p.2 * d.2 = _
        ring
  have hd : d ≠ 0 := by
    intro hz
    apply hL
    apply ContinuousLinearMap.ext
    intro p
    rw [hrepr]
    simp [hz]
  refine ⟨d, hd, ?_, ?_⟩
  · intro p hp
    simpa only [hrepr] using hmin p hp
  · intro p hp
    simpa only [hrepr] using hmax p hp

/-- A strict pair on the actual vertex hull weakly supports every intact
face region inside that hull. Reversal accounts for the max/min convention
in `StrictAntipodalPair`. -/
theorem geometricSupportPair_of_strictAntipodal {g : Incidence}
    (geom : FaceGeometry g) (f : Fin g.faces.length) (u v : Nat)
    (vertices : Set Plane)
    (hface : geom.region f ⊆ convexHull ℝ vertices)
    (hpair : StrictAntipodalPair vertices (geom.vertex f u) (geom.vertex f v)) :
    GeometricSupportPair geom f u v := by
  obtain ⟨_, _, _, L, hL, hmax, hmin⟩ := hpair
  apply geometricSupportPair_of_functional geom f u v (-L) (neg_ne_zero.mpr hL)
  · intro p hp
    have hbound : L p ≤ L (geom.vertex f u) := by
      by_cases heq : p = geom.vertex f u
      · simp [heq]
      · exact (hmax p (hface hp) heq).le
    simpa using neg_le_neg hbound
  · intro p hp
    have hbound : L (geom.vertex f v) ≤ L p := by
      by_cases heq : p = geom.vertex f v
      · simp [heq]
      · exact (hmin p (hface hp) heq).le
    simpa using neg_le_neg hbound

/-- Sorting the endpoint labels does not change geometric support. -/
theorem GeometricSupportPair.ordered {g : Incidence} {geom : FaceGeometry g}
    {f : Fin g.faces.length} {u v : Nat} (h : GeometricSupportPair geom f u v) :
    GeometricSupportPair geom f (orderedPair u v).1 (orderedPair u v).2 := by
  rcases le_total u v with huv | hvu
  · simpa only [orderedPair, min_eq_left huv, max_eq_right huv] using h
  · simpa only [orderedPair, min_eq_right hvu, max_eq_left hvu] using h.symm

/-- Actual planar points of the original face labels, allowing repetitions
in the coordinate map. The nondegenerate witnesses below force their own
three or four chosen labels to be distinct. -/
def faceVertices {g : Incidence} (geom : FaceGeometry g)
    (f : Fin g.faces.length) : Finset Plane := by
  classical
  exact ((g.faces.getD f.val []).map (geom.vertex f)).toFinset

@[simp] theorem mem_faceVertices {g : Incidence} (geom : FaceGeometry g)
    (f : Fin g.faces.length) (p : Plane) :
    p ∈ faceVertices geom f ↔ ∃ v ∈ g.faces.getD f.val [], geom.vertex f v = p := by
  classical
  simp [faceVertices]

/-- Face containment transfers its nonempty interior to the actual vertex
hull, so no separate full-span assumption is needed in the support theorem. -/
theorem faceVertices_affineSpan_eq_top {g : Incidence}
    (geom : FaceGeometry g) (f : Fin g.faces.length)
    (hface : geom.region f ⊆ convexHull ℝ (faceVertices geom f : Set Plane)) :
    affineSpan ℝ (faceVertices geom f : Set Plane) = ⊤ := by
  apply affineSpan_eq_top_of_nonempty_interior
  exact (geom.interior_nonempty f).mono (interior_mono hface)

/-- A specified nondegenerate triangle containing the intact face supplies
an enumerated model with exactly those hull labels and exactly the other
original labels omitted. All three stored pairs have real support witnesses. -/
theorem exists_geometric_triangular_model {g : Incidence}
    (geom : FaceGeometry g) (f : Fin g.faces.length)
    (hnodup : (g.faces.getD f.val []).Nodup)
    (a b c : Nat)
    (ha : a ∈ g.faces.getD f.val []) (hb : b ∈ g.faces.getD f.val [])
    (hc : c ∈ g.faces.getD f.val [])
    (harea : planarArea (geom.vertex f a) (geom.vertex f b) (geom.vertex f c) ≠ 0)
    (hface : geom.region f ⊆ convexHull ℝ
      ({geom.vertex f a, geom.vertex f b, geom.vertex f c} : Set Plane)) :
    ∃ m ∈ modelsFor (g.faces.getD f.val []),
      m.hull.toFinset = {a, b, c} ∧
      m.omitted.toFinset = (g.faces.getD f.val []).toFinset \ {a, b, c} ∧
      ∀ p ∈ m.pairs, GeometricSupportPair geom f p.1 p.2 := by
  have hab : a ≠ b := by
    intro h
    apply harea
    simp [h, planarArea]
  have hac : a ≠ c := by
    intro h
    apply harea
    simp [h, planarArea]
  have hbc : b ≠ c := by
    intro h
    apply harea
    rw [h]
    unfold planarArea
    ring
  obtain ⟨hsab, hsbc, hsca⟩ := triangle_all_three_strict_support_pairs harea
  have hsab' := geometricSupportPair_of_strictAntipodal geom f a b _ hface hsab
  have hsbc' := geometricSupportPair_of_strictAntipodal geom f b c _ hface hsbc
  have hsca' := geometricSupportPair_of_strictAntipodal geom f c a _ hface hsca
  apply exists_supported_triangular_model (g.faces.getD f.val []) {a, b, c}
    hnodup (by intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
               rcases hv with rfl | rfl | rfl <;> assumption)
    (by simp [hab, hac, hbc]) (GeometricSupportPair geom f)
  intro u hu v hv huv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl
  · exact False.elim (huv rfl)
  · exact hsab'
  · exact hsca'.symm
  · exact hsab'.symm
  · exact False.elim (huv rfl)
  · exact hsbc'
  · exact hsca'
  · exact hsbc'.symm
  · exact False.elim (huv rfl)

/-- A three-vertex actual hull is enough to select a genuine model; no
triangle labels or certificate model indices are assumed in this statement. -/
theorem exists_geometric_model_of_actual_triangle {g : Incidence}
    (geom : FaceGeometry g) (f : Fin g.faces.length)
    (hnodup : (g.faces.getD f.val []).Nodup)
    (hface : geom.region f ⊆ convexHull ℝ (faceVertices geom f : Set Plane))
    (hcard : (hullVertices (faceVertices geom f)).card = 3) :
    ∃ m ∈ modelsFor (g.faces.getD f.val []),
      ∀ p ∈ m.pairs, GeometricSupportPair geom f p.1 p.2 := by
  classical
  obtain ⟨a, ha, b, hb, c, hc, harea, hhull, _, _, _⟩ :=
    finite_planar_actual_triangle_all_pairs (faceVertices geom f)
      (faceVertices_affineSpan_eq_top geom f hface) hcard
  obtain ⟨u, hu, rfl⟩ := (mem_faceVertices geom f a).mp ha
  obtain ⟨v, hv, rfl⟩ := (mem_faceVertices geom f b).mp hb
  obtain ⟨w, hw, rfl⟩ := (mem_faceVertices geom f c).mp hc
  have hhull' : convexHull ℝ
      ({geom.vertex f u, geom.vertex f v, geom.vertex f w} : Set Plane) =
      convexHull ℝ (faceVertices geom f : Set Plane) := by
    have hcoerce : (hullVertices (faceVertices geom f) : Set Plane) =
        {geom.vertex f u, geom.vertex f v, geom.vertex f w} := by
      simp only [hhull, Finset.coe_insert, Finset.coe_singleton]
    rw [← hcoerce, coe_hullVertices]
    exact convexHull_extremePoints_of_finite (faceVertices geom f).finite_toSet
  obtain ⟨m, hm, _, _, hs⟩ := exists_geometric_triangular_model geom f hnodup
    u v w hu hv hw harea (by simpa only [hhull'] using hface)
  exact ⟨m, hm, hs⟩

/-- Four actual support endpoints already in the original boundary order
supply exactly the two diagonal pairs stored by the four-port model. -/
theorem exists_geometric_fourPort_model {g : Incidence}
    (geom : FaceGeometry g) (f : Fin g.faces.length)
    (a b c d : Nat) (horder : [a, b, c, d].Sublist (g.faces.getD f.val []))
    (hac : GeometricSupportPair geom f a c)
    (hbd : GeometricSupportPair geom f b d) :
    ∃ m ∈ modelsFor (g.faces.getD f.val []),
      ∀ p ∈ m.pairs, GeometricSupportPair geom f p.1 p.2 := by
  refine ⟨fourPortModel [a, b, c, d],
    fourPortModel_mem_modelsFor horder (by rfl), ?_⟩
  intro p hp
  have hp' : p = orderedPair a c ∨ p = orderedPair b d := by
    simpa [fourPortModel] using hp
  rcases hp' with rfl | rfl
  · exact hac.ordered
  · exact hbd.ordered

/-- The exact boundary-order input still needed for arbitrary simple faces:
any two disjoint strict antipodal pairs can be read as alternating endpoints
of a four-element subsequence of the original face cycle. The equality of
sorted endpoint pairs is independent of support models and their indices. -/
def AntipodalPairsAlternate {g : Incidence} (geom : FaceGeometry g)
    (f : Fin g.faces.length) : Prop :=
  ∀ a ∈ g.faces.getD f.val [], ∀ b ∈ g.faces.getD f.val [],
  ∀ c ∈ g.faces.getD f.val [], ∀ d ∈ g.faces.getD f.val [],
    StrictAntipodalPair (faceVertices geom f : Set Plane) (geom.vertex f a) (geom.vertex f b) →
    StrictAntipodalPair (faceVertices geom f : Set Plane) (geom.vertex f c) (geom.vertex f d) →
    a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    ∃ w x y z : Nat, [w, x, y, z].Sublist (g.faces.getD f.val []) ∧
      ((orderedPair w y = orderedPair a b ∧ orderedPair x z = orderedPair c d) ∨
       (orderedPair w y = orderedPair c d ∧ orderedPair x z = orderedPair a b))

/-- The existing geometric support dichotomy, together with the explicit
cyclic-order property, selects a supported certificate model for any intact
face contained in its finite vertex hull. -/
theorem exists_geometric_model_of_alternating_pairs {g : Incidence}
    (geom : FaceGeometry g) (f : Fin g.faces.length)
    (hnodup : (g.faces.getD f.val []).Nodup)
    (hface : geom.region f ⊆ convexHull ℝ (faceVertices geom f : Set Plane))
    (halternate : AntipodalPairsAlternate geom f) :
    ∃ m ∈ modelsFor (g.faces.getD f.val []),
      ∀ p ∈ m.pairs, GeometricSupportPair geom f p.1 p.2 := by
  by_cases htriangle : (hullVertices (faceVertices geom f)).card = 3
  · exact exists_geometric_model_of_actual_triangle geom f hnodup hface htriangle
  have hspan := faceVertices_affineSpan_eq_top geom f hface
  have hmin : 2 < (hullVertices (faceVertices geom f)).card := by
    simpa using finrank_lt_card_hullVertices (faceVertices geom f) hspan
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hac, had, hbc, hbd⟩ :=
    finite_planar_actual_hull_two_disjoint_strict_pairs (faceVertices geom f)
      hspan (by omega)
  obtain ⟨u, hu, rfl⟩ := (mem_faceVertices geom f a).mp ha
  obtain ⟨v, hv, rfl⟩ := (mem_faceVertices geom f b).mp hb
  obtain ⟨r, hr, rfl⟩ := (mem_faceVertices geom f c).mp hc
  obtain ⟨s, hs, rfl⟩ := (mem_faceVertices geom f d).mp hd
  obtain ⟨w, x, y, z, horder, hpairs⟩ := halternate u hu v hv r hr s hs hab hcd
    (fun heq => hac (congrArg (geom.vertex f) heq))
    (fun heq => had (congrArg (geom.vertex f) heq))
    (fun heq => hbc (congrArg (geom.vertex f) heq))
    (fun heq => hbd (congrArg (geom.vertex f) heq))
  have huv := (geometricSupportPair_of_strictAntipodal geom f u v _ hface hab).ordered
  have hrs := (geometricSupportPair_of_strictAntipodal geom f r s _ hface hcd).ordered
  apply exists_geometric_fourPort_model geom f w x y z horder
  · apply support_of_orderedPair
    rcases hpairs with ⟨hwy, _⟩ | ⟨hwy, _⟩
    · simpa only [hwy] using huv
    · simpa only [hwy] using hrs
  · apply support_of_orderedPair
    rcases hpairs with ⟨_, hxz⟩ | ⟨_, hxz⟩
    · simpa only [hxz] using hrs
    · simpa only [hxz] using huv

/-- Independent local witnesses select one in-range model for every table
row. This proves the existence of the assignment; its indices are not an
additional geometric assumption. -/
theorem exists_admissible_model_selection (table : List (List Model))
    (P : Nat → Model → Prop)
    (hlocal : ∀ i < table.length, ∃ m ∈ table.getD i [], P i m) :
    ∃ a : Assignment, AdmissibleAssignment table a ∧
      ∀ i < table.length, P i (selectedModel table a i) := by
  induction table generalizing P with
  | nil =>
    refine ⟨[], trivial, ?_⟩
    intro i hi
    simp at hi
  | cons ms rest ih =>
    obtain ⟨m, hm, hPm⟩ := hlocal 0 (by simp)
    have hm' : m ∈ ms := by simpa using hm
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hm'
    have hget : ms.getD j.val default = m := by
      exact (List.getD_eq_get ms default j).trans hj
    obtain ⟨a, ha, hPa⟩ := ih (fun i => P (i + 1)) (by
      intro i hi
      simpa using hlocal (i + 1) (by simpa using Nat.succ_lt_succ hi))
    refine ⟨j.val :: a, ⟨j.isLt, ha⟩, ?_⟩
    intro i hi
    cases i with
    | zero =>
      change P 0 (ms.getD j.val default)
      rwa [hget]
    | succ i =>
      have hi' : i < rest.length := by simpa using hi
      simpa [selectedModel] using hPa i hi'

theorem modelTable_getD (g : Incidence) (f : Fin g.faces.length) :
    (modelTable g).getD f.val [] = modelsFor (g.faces.getD f.val []) := by
  unfold modelTable
  rw [List.getD_eq_getElem _ _ (by simpa using f.isLt),
    List.getD_eq_getElem _ _ f.isLt]
  simp

/-- Per-face geometric model witnesses assemble into precisely the
`ModelsGeometricallySupported` hypothesis of the trail-placement theorem,
with membership in the certificate's exhaustive assignment list. -/
theorem exists_geometrically_supported_assignment {g : Incidence}
    (geom : FaceGeometry g)
    (hlocal : ∀ f : Fin g.faces.length,
      ∃ m ∈ modelsFor (g.faces.getD f.val []),
        ∀ p ∈ m.pairs, GeometricSupportPair geom f p.1 p.2) :
    ∃ a ∈ assignments g, ModelsGeometricallySupported geom (modelTable g) a := by
  let P : Nat → Model → Prop := fun i m =>
    ∀ hi : i < g.faces.length, ∀ p ∈ m.pairs,
      GeometricSupportPair geom ⟨i, hi⟩ p.1 p.2
  have hlength : (modelTable g).length = g.faces.length := by simp [modelTable]
  obtain ⟨a, ha, hPa⟩ := exists_admissible_model_selection (modelTable g) P (by
    intro i hi
    have hi' : i < g.faces.length := by simpa only [hlength] using hi
    obtain ⟨m, hm, hp⟩ := hlocal ⟨i, hi'⟩
    refine ⟨m, ?_, ?_⟩
    · simpa only [modelTable_getD g ⟨i, hi'⟩] using hm
    · intro hbound p hmem
      exact hp p hmem)
  refine ⟨a, (mem_assignments g a).mpr ha, ?_⟩
  intro f p hp
  exact hPa f.val (by simpa only [hlength] using f.isLt) f.isLt p hp

/-- Geometry-to-certificate input bridge. The actual geometric conditions
are face containment, simple labelled face cycles, and the stated
antipodal/boundary-order property. The support functionals and all model
indices are constructed by the proof. -/
theorem exists_supported_assignment_of_alternating_faces {g : Incidence}
    (geom : FaceGeometry g)
    (hnodup : ∀ f : Fin g.faces.length, (g.faces.getD f.val []).Nodup)
    (hface : ∀ f, geom.region f ⊆ convexHull ℝ (faceVertices geom f : Set Plane))
    (halternate : ∀ f, AntipodalPairsAlternate geom f) :
    ∃ a ∈ assignments g, ModelsGeometricallySupported geom (modelTable g) a := by
  apply exists_geometrically_supported_assignment geom
  intro f
  exact exists_geometric_model_of_alternating_pairs geom f (hnodup f)
    (hface f) (halternate f)

/-! ## Preserve the geometric meaning of omitted labels -/

/-- The local geometric meaning of a selected conservative model. The hull
labels belong to the original face cycle, and each omitted label is a
different original label whose point lies in their actual planar hull.
For a four-port model no omitted labels are asserted. This definition
contains no certificate-rejection or unfolding conclusion. -/
def FaceModelRealized {g : Incidence} (geom : FaceGeometry g)
    (f : Fin g.faces.length) (m : Model) : Prop :=
  (∀ p ∈ m.pairs, GeometricSupportPair geom f p.1 p.2) ∧
  (∀ v ∈ m.hull, v ∈ g.faces.getD f.val []) ∧
  (∀ v ∈ m.omitted, v ∈ g.faces.getD f.val [] ∧ v ∉ m.hull ∧
    geom.vertex f v ∈ convexHull ℝ
      (geom.vertex f '' (m.hull.toFinset : Set Nat)))

/-- Every stored hull label is an actual extreme point of the original
face hull. This records geometric provenance which weak support alone
would not retain at a flat marked vertex. -/
def FaceModelHullExtreme {g : Incidence} (geom : FaceGeometry g)
    (f : Fin g.faces.length) (m : Model) : Prop :=
  ∀ v ∈ m.hull, geom.vertex f v ∈
    (convexHull ℝ (faceVertices geom f : Set Plane)).extremePoints ℝ

/-- The actual strict antipodal witnesses behind every stored support
pair. Strictness is retained for later refinements by actual hull vertices. -/
def FaceModelStrict {g : Incidence} (geom : FaceGeometry g)
    (f : Fin g.faces.length) (m : Model) : Prop :=
  ∀ p ∈ m.pairs, StrictAntipodalPair (faceVertices geom f : Set Plane)
    (geom.vertex f p.1) (geom.vertex f p.2)

theorem strictAntipodalPair_ordered (point : Nat → Plane) (vertices : Set Plane)
    {u v : Nat} (h : StrictAntipodalPair vertices (point u) (point v)) :
    StrictAntipodalPair vertices (point (orderedPair u v).1) (point (orderedPair u v).2) := by
  by_cases huv : u ≤ v
  · simpa only [orderedPair, min_eq_left huv, max_eq_right huv] using h
  · have hvu : v ≤ u := by omega
    simpa only [orderedPair, min_eq_right hvu, max_eq_left hvu] using h.symm

/-- The triangular model retains the geometric information needed by the
global-hull exclusion, as well as its three supporting pairs. -/
theorem exists_realized_triangular_model_with_hull {g : Incidence}
    (geom : FaceGeometry g) (f : Fin g.faces.length)
    (hnodup : (g.faces.getD f.val []).Nodup)
    (a b c : Nat)
    (ha : a ∈ g.faces.getD f.val []) (hb : b ∈ g.faces.getD f.val [])
    (hc : c ∈ g.faces.getD f.val [])
    (harea : planarArea (geom.vertex f a) (geom.vertex f b) (geom.vertex f c) ≠ 0)
    (hface : geom.region f ⊆ convexHull ℝ
      ({geom.vertex f a, geom.vertex f b, geom.vertex f c} : Set Plane)) :
    ∃ m ∈ modelsFor (g.faces.getD f.val []),
      m.hull.toFinset = {a, b, c} ∧ FaceModelRealized geom f m := by
  obtain ⟨m, hm, hhull, homit, hs⟩ :=
    exists_geometric_triangular_model geom f hnodup a b c ha hb hc harea hface
  have hlabels (v : Nat) : v ∈ m.hull ↔ v ∈ ({a, b, c} : Finset Nat) := by
    rw [← hhull, List.mem_toFinset]
  have himage : geom.vertex f '' (m.hull.toFinset : Set Nat) =
      ({geom.vertex f a, geom.vertex f b, geom.vertex f c} : Set Plane) := by
    simp only [hhull, Finset.coe_insert, Finset.coe_singleton,
      Set.image_insert_eq, Set.image_singleton]
  refine ⟨m, hm, hhull, hs, ?_, ?_⟩
  · intro v hv
    have hv' := (hlabels v).mp hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
    rcases hv' with rfl | rfl | rfl <;> assumption
  · intro v hv
    have hv' : v ∈ (g.faces.getD f.val []).toFinset \ {a, b, c} := by
      rw [← homit]
      exact List.mem_toFinset.mpr hv
    obtain ⟨hcycle, hnot⟩ := Finset.mem_sdiff.mp hv'
    have hcycle' := List.mem_toFinset.mp hcycle
    refine ⟨hcycle', fun hh => hnot ((hlabels v).mp hh), ?_⟩
    rw [himage]
    exact hface (geom.vertex_mem f v hcycle')

theorem exists_realized_triangular_model {g : Incidence}
    (geom : FaceGeometry g) (f : Fin g.faces.length)
    (hnodup : (g.faces.getD f.val []).Nodup)
    (a b c : Nat)
    (ha : a ∈ g.faces.getD f.val []) (hb : b ∈ g.faces.getD f.val [])
    (hc : c ∈ g.faces.getD f.val [])
    (harea : planarArea (geom.vertex f a) (geom.vertex f b) (geom.vertex f c) ≠ 0)
    (hface : geom.region f ⊆ convexHull ℝ
      ({geom.vertex f a, geom.vertex f b, geom.vertex f c} : Set Plane)) :
    ∃ m ∈ modelsFor (g.faces.getD f.val []), FaceModelRealized geom f m := by
  obtain ⟨m, hm, _, hreal⟩ := exists_realized_triangular_model_with_hull
    geom f hnodup a b c ha hb hc harea hface
  exact ⟨m, hm, hreal⟩

/-- Choosing the labels of the actual three-point hull also supplies the
omitted-point hull inclusions. Those inclusions are derived from intact-face
containment, rather than supplied as independent model assumptions. -/
theorem exists_realized_strict_model_of_actual_triangle {g : Incidence}
    (geom : FaceGeometry g) (f : Fin g.faces.length)
    (hnodup : (g.faces.getD f.val []).Nodup)
    (hface : geom.region f ⊆ convexHull ℝ (faceVertices geom f : Set Plane))
    (hcard : (hullVertices (faceVertices geom f)).card = 3) :
    ∃ m ∈ modelsFor (g.faces.getD f.val []),
      FaceModelRealized geom f m ∧ FaceModelHullExtreme geom f m ∧ FaceModelStrict geom f m := by
  classical
  obtain ⟨a, ha, b, hb, c, hc, harea, hhull, hab, hbc, hca⟩ :=
    finite_planar_actual_triangle_all_pairs (faceVertices geom f)
      (faceVertices_affineSpan_eq_top geom f hface) hcard
  obtain ⟨u, hu, rfl⟩ := (mem_faceVertices geom f a).mp ha
  obtain ⟨v, hv, rfl⟩ := (mem_faceVertices geom f b).mp hb
  obtain ⟨w, hw, rfl⟩ := (mem_faceVertices geom f c).mp hc
  have hhull' : convexHull ℝ
      ({geom.vertex f u, geom.vertex f v, geom.vertex f w} : Set Plane) =
      convexHull ℝ (faceVertices geom f : Set Plane) := by
    have hcoerce : (hullVertices (faceVertices geom f) : Set Plane) =
        {geom.vertex f u, geom.vertex f v, geom.vertex f w} := by
      simp only [hhull, Finset.coe_insert, Finset.coe_singleton]
    rw [← hcoerce, coe_hullVertices]
    exact convexHull_extremePoints_of_finite (faceVertices geom f).finite_toSet
  have huv : u ≠ v := fun heq => hab.2.2.1 (congrArg (geom.vertex f) heq)
  have hvw : v ≠ w := fun heq => hbc.2.2.1 (congrArg (geom.vertex f) heq)
  have huw : u ≠ w := fun heq => hca.2.2.1 (congrArg (geom.vertex f) heq.symm)
  obtain ⟨m, hm, hlabels, homitted, hstrict⟩ := exists_supported_triangular_model
    (g.faces.getD f.val []) {u, v, w} hnodup
    (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
    (by simp [huv, huw, hvw])
    (fun x y => StrictAntipodalPair (faceVertices geom f : Set Plane)
      (geom.vertex f x) (geom.vertex f y)) (by
      intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact False.elim (hxy rfl)
      · exact hab
      · exact hca.symm
      · exact hab.symm
      · exact False.elim (hxy rfl)
      · exact hbc
      · exact hca
      · exact hbc.symm
      · exact False.elim (hxy rfl))
  have hlabelmem (x : Nat) : x ∈ m.hull ↔ x ∈ ({u, v, w} : Finset Nat) := by
    rw [← hlabels, List.mem_toFinset]
  have hreal : FaceModelRealized geom f m := by
    refine ⟨fun p hp => geometricSupportPair_of_strictAntipodal geom f p.1 p.2 _
      hface (hstrict p hp), ?_, ?_⟩
    · intro x hx
      have hx' := (hlabelmem x).mp hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
      rcases hx' with rfl | rfl | rfl <;> assumption
    · intro x hx
      have hx' : x ∈ (g.faces.getD f.val []).toFinset \ {u, v, w} := by
        rw [← homitted]
        exact List.mem_toFinset.mpr hx
      obtain ⟨hxcycle, hxnot⟩ := Finset.mem_sdiff.mp hx'
      refine ⟨List.mem_toFinset.mp hxcycle, fun h => hxnot ((hlabelmem x).mp h), ?_⟩
      have himage : geom.vertex f '' (m.hull.toFinset : Set Nat) =
          ({geom.vertex f u, geom.vertex f v, geom.vertex f w} : Set Plane) := by
        simp only [hlabels, Finset.coe_insert, Finset.coe_singleton,
          Set.image_insert_eq, Set.image_singleton]
      rw [himage, hhull']
      exact hface (geom.vertex_mem f x (List.mem_toFinset.mp hxcycle))
  refine ⟨m, hm, hreal, ?_, hstrict⟩
  intro x hx
  have hx' := (hlabelmem x).mp hx
  have hmem : geom.vertex f x ∈ hullVertices (faceVertices geom f) := by
    rw [hhull]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
    rcases hx' with rfl | rfl | rfl <;> tauto
  rw [← coe_hullVertices]
  exact Finset.mem_coe.mpr hmem

theorem exists_realized_extreme_model_of_actual_triangle {g : Incidence}
    (geom : FaceGeometry g) (f : Fin g.faces.length)
    (hnodup : (g.faces.getD f.val []).Nodup)
    (hface : geom.region f ⊆ convexHull ℝ (faceVertices geom f : Set Plane))
    (hcard : (hullVertices (faceVertices geom f)).card = 3) :
    ∃ m ∈ modelsFor (g.faces.getD f.val []),
      FaceModelRealized geom f m ∧ FaceModelHullExtreme geom f m := by
  obtain ⟨m, hm, hreal, hextreme, _⟩ := exists_realized_strict_model_of_actual_triangle
    geom f hnodup hface hcard
  exact ⟨m, hm, hreal, hextreme⟩

theorem exists_realized_model_of_actual_triangle {g : Incidence}
    (geom : FaceGeometry g) (f : Fin g.faces.length)
    (hnodup : (g.faces.getD f.val []).Nodup)
    (hface : geom.region f ⊆ convexHull ℝ (faceVertices geom f : Set Plane))
    (hcard : (hullVertices (faceVertices geom f)).card = 3) :
    ∃ m ∈ modelsFor (g.faces.getD f.val []), FaceModelRealized geom f m := by
  obtain ⟨m, hm, hreal, _⟩ := exists_realized_extreme_model_of_actual_triangle
    geom f hnodup hface hcard
  exact ⟨m, hm, hreal⟩

/-- The four-port branch records its original labels and real supports,
while making no unsupported omission claim about the other face vertices. -/
theorem fourPortModel_realized {g : Incidence}
    (geom : FaceGeometry g) (f : Fin g.faces.length)
    (a b c d : Nat) (horder : [a, b, c, d].Sublist (g.faces.getD f.val []))
    (hac : GeometricSupportPair geom f a c)
    (hbd : GeometricSupportPair geom f b d) :
    FaceModelRealized geom f (fourPortModel [a, b, c, d]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have hp' : p = orderedPair a c ∨ p = orderedPair b d := by
      simpa [fourPortModel] using hp
    rcases hp' with rfl | rfl
    · exact hac.ordered
    · exact hbd.ordered
  · intro v hv
    exact horder.subset hv
  · intro v hv
    simp [fourPortModel] at hv

/-- The geometric support dichotomy selects an enumerated model with its
omitted-point semantics intact. Only the original cyclic-order hypothesis
remains separate from the finite planar support theorem. -/
theorem exists_realized_strict_model_of_alternating_pairs {g : Incidence}
    (geom : FaceGeometry g) (f : Fin g.faces.length)
    (hnodup : (g.faces.getD f.val []).Nodup)
    (hface : geom.region f ⊆ convexHull ℝ (faceVertices geom f : Set Plane))
    (halternate : AntipodalPairsAlternate geom f) :
    ∃ m ∈ modelsFor (g.faces.getD f.val []),
      FaceModelRealized geom f m ∧ FaceModelHullExtreme geom f m ∧ FaceModelStrict geom f m := by
  by_cases htriangle : (hullVertices (faceVertices geom f)).card = 3
  · exact exists_realized_strict_model_of_actual_triangle geom f hnodup hface htriangle
  have hspan := faceVertices_affineSpan_eq_top geom f hface
  have hmin : 2 < (hullVertices (faceVertices geom f)).card := by
    simpa using finrank_lt_card_hullVertices (faceVertices geom f) hspan
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hac, had, hbc, hbd⟩ :=
    finite_planar_actual_hull_two_disjoint_strict_pairs (faceVertices geom f)
      hspan (by omega)
  obtain ⟨u, hu, rfl⟩ := (mem_faceVertices geom f a).mp ha
  obtain ⟨v, hv, rfl⟩ := (mem_faceVertices geom f b).mp hb
  obtain ⟨r, hr, rfl⟩ := (mem_faceVertices geom f c).mp hc
  obtain ⟨s, hs, rfl⟩ := (mem_faceVertices geom f d).mp hd
  obtain ⟨w, x, y, z, horder, hpairs⟩ := halternate u hu v hv r hr s hs hab hcd
    (fun heq => hac (congrArg (geom.vertex f) heq))
    (fun heq => had (congrArg (geom.vertex f) heq))
    (fun heq => hbc (congrArg (geom.vertex f) heq))
    (fun heq => hbd (congrArg (geom.vertex f) heq))
  have huv := (geometricSupportPair_of_strictAntipodal geom f u v _ hface hab).ordered
  have hrs := (geometricSupportPair_of_strictAntipodal geom f r s _ hface hcd).ordered
  have hwy : GeometricSupportPair geom f w y := by
    apply support_of_orderedPair
    rcases hpairs with ⟨hwy, _⟩ | ⟨hwy, _⟩
    · simpa only [hwy] using huv
    · simpa only [hwy] using hrs
  have hxz : GeometricSupportPair geom f x z := by
    apply support_of_orderedPair
    rcases hpairs with ⟨_, hxz⟩ | ⟨_, hxz⟩
    · simpa only [hxz] using hrs
    · simpa only [hxz] using huv
  refine ⟨fourPortModel [w, x, y, z],
    fourPortModel_mem_modelsFor horder rfl,
    fourPortModel_realized geom f w x y z horder hwy hxz, ?_, ?_⟩
  swap
  · intro p hp
    have hp' : p = orderedPair w y ∨ p = orderedPair x z := by
      simpa [fourPortModel] using hp
    have hUV := strictAntipodalPair_ordered (geom.vertex f) (faceVertices geom f : Set Plane) hab
    have hRS := strictAntipodalPair_ordered (geom.vertex f) (faceVertices geom f : Set Plane) hcd
    rcases hpairs with ⟨hfirst, hsecond⟩ | ⟨hfirst, hsecond⟩
    · rcases hp' with rfl | rfl
      · simpa only [hfirst] using hUV
      · simpa only [hsecond] using hRS
    · rcases hp' with rfl | rfl
      · simpa only [hfirst] using hRS
      · simpa only [hsecond] using hUV
  have hpairset (i j : Nat) :
      ({(orderedPair i j).1, (orderedPair i j).2} : Finset Nat) = {i, j} := by
    by_cases hij : i ≤ j
    · simp [orderedPair, min_eq_left hij, max_eq_right hij]
    · have hji : j ≤ i := by omega
      simp [orderedPair, min_eq_right hji, max_eq_left hji, Finset.pair_comm]
  have hports : ({w, x, y, z} : Finset Nat) = {u, v, r, s} := by
    have hsplit : ({w, x, y, z} : Finset Nat) = {w, y} ∪ {x, z} := by
      ext t
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
      tauto
    rw [hsplit]
    rcases hpairs with ⟨hfirst, hsecond⟩ | ⟨hfirst, hsecond⟩
    all_goals
      have hfirst' := congrArg (fun p : Pair => ({p.1, p.2} : Finset Nat)) hfirst
      have hsecond' := congrArg (fun p : Pair => ({p.1, p.2} : Finset Nat)) hsecond
      simp only [hpairset] at hfirst' hsecond'
      rw [hfirst', hsecond']
      ext t
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
      tauto
  intro t ht
  have ht' : t ∈ ({u, v, r, s} : Finset Nat) := by
    rw [← hports]
    simpa [fourPortModel] using ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht'
  rcases ht' with rfl | rfl | rfl | rfl
  · exact hab.endpoints_extreme.1
  · exact hab.endpoints_extreme.2
  · exact hcd.endpoints_extreme.1
  · exact hcd.endpoints_extreme.2

theorem exists_realized_extreme_model_of_alternating_pairs {g : Incidence}
    (geom : FaceGeometry g) (f : Fin g.faces.length)
    (hnodup : (g.faces.getD f.val []).Nodup)
    (hface : geom.region f ⊆ convexHull ℝ (faceVertices geom f : Set Plane))
    (halternate : AntipodalPairsAlternate geom f) :
    ∃ m ∈ modelsFor (g.faces.getD f.val []),
      FaceModelRealized geom f m ∧ FaceModelHullExtreme geom f m := by
  obtain ⟨m, hm, hreal, hextreme, _⟩ := exists_realized_strict_model_of_alternating_pairs
    geom f hnodup hface halternate
  exact ⟨m, hm, hreal, hextreme⟩

theorem exists_realized_model_of_alternating_pairs {g : Incidence}
    (geom : FaceGeometry g) (f : Fin g.faces.length)
    (hnodup : (g.faces.getD f.val []).Nodup)
    (hface : geom.region f ⊆ convexHull ℝ (faceVertices geom f : Set Plane))
    (halternate : AntipodalPairsAlternate geom f) :
    ∃ m ∈ modelsFor (g.faces.getD f.val []), FaceModelRealized geom f m := by
  obtain ⟨m, hm, hreal, _⟩ := exists_realized_extreme_model_of_alternating_pairs
    geom f hnodup hface halternate
  exact ⟨m, hm, hreal⟩

/-- Local realized models give one admissible certificate assignment while
preserving every local geometric property, including hull omissions. -/
theorem exists_realized_assignment {g : Incidence}
    (geom : FaceGeometry g)
    (hlocal : ∀ f : Fin g.faces.length,
      ∃ m ∈ modelsFor (g.faces.getD f.val []), FaceModelRealized geom f m) :
    ∃ a ∈ assignments g, ∀ f : Fin g.faces.length,
      FaceModelRealized geom f (selectedModel (modelTable g) a f.val) := by
  let P : Nat → Model → Prop := fun i m =>
    ∀ hi : i < g.faces.length, FaceModelRealized geom ⟨i, hi⟩ m
  have hlength : (modelTable g).length = g.faces.length := by simp [modelTable]
  obtain ⟨a, ha, hPa⟩ := exists_admissible_model_selection (modelTable g) P (by
    intro i hi
    have hi' : i < g.faces.length := by simpa only [hlength] using hi
    obtain ⟨m, hm, hp⟩ := hlocal ⟨i, hi'⟩
    refine ⟨m, ?_, ?_⟩
    · simpa only [modelTable_getD g ⟨i, hi'⟩] using hm
    · intro hbound
      exact hp)
  exact ⟨a, (mem_assignments g a).mpr ha,
    fun f => hPa f.val (by simpa only [hlength] using f.isLt) f.isLt⟩

theorem exists_realized_assignment_of_alternating_faces {g : Incidence}
    (geom : FaceGeometry g)
    (hnodup : ∀ f : Fin g.faces.length, (g.faces.getD f.val []).Nodup)
    (hface : ∀ f, geom.region f ⊆ convexHull ℝ (faceVertices geom f : Set Plane))
    (halternate : ∀ f, AntipodalPairsAlternate geom f) :
    ∃ a ∈ assignments g, ∀ f : Fin g.faces.length,
      FaceModelRealized geom f (selectedModel (modelTable g) a f.val) := by
  apply exists_realized_assignment geom
  intro f
  exact exists_realized_model_of_alternating_pairs geom f (hnodup f)
    (hface f) (halternate f)

/-- Selection retains the actual extreme-point provenance of every port,
in addition to all existing realization and omission statements. -/
theorem exists_realized_strict_assignment_of_alternating_faces {g : Incidence}
    (geom : FaceGeometry g)
    (hnodup : ∀ f : Fin g.faces.length, (g.faces.getD f.val []).Nodup)
    (hface : ∀ f, geom.region f ⊆ convexHull ℝ (faceVertices geom f : Set Plane))
    (halternate : ∀ f, AntipodalPairsAlternate geom f) :
    ∃ a ∈ assignments g, ∀ f : Fin g.faces.length,
      FaceModelRealized geom f (selectedModel (modelTable g) a f.val) ∧
        FaceModelHullExtreme geom f (selectedModel (modelTable g) a f.val) ∧
        FaceModelStrict geom f (selectedModel (modelTable g) a f.val) := by
  let P : Nat → Model → Prop := fun i m => ∀ hi : i < g.faces.length,
    FaceModelRealized geom ⟨i, hi⟩ m ∧ FaceModelHullExtreme geom ⟨i, hi⟩ m ∧
      FaceModelStrict geom ⟨i, hi⟩ m
  have hlength : (modelTable g).length = g.faces.length := by simp [modelTable]
  obtain ⟨a, ha, hPa⟩ := exists_admissible_model_selection (modelTable g) P (by
    intro i hi
    have hi' : i < g.faces.length := by simpa only [hlength] using hi
    obtain ⟨m, hm, hreal, hextreme, hstrict⟩ := exists_realized_strict_model_of_alternating_pairs
      geom ⟨i, hi'⟩ (hnodup _) (hface _) (halternate _)
    refine ⟨m, ?_, ?_⟩
    · simpa only [modelTable_getD g ⟨i, hi'⟩] using hm
    · intro hbound
      exact ⟨hreal, hextreme, hstrict⟩)
  exact ⟨a, (mem_assignments g a).mpr ha,
    fun f => hPa f.val (by simpa only [hlength] using f.isLt) f.isLt⟩

theorem exists_realized_extreme_assignment_of_alternating_faces {g : Incidence}
    (geom : FaceGeometry g)
    (hnodup : ∀ f : Fin g.faces.length, (g.faces.getD f.val []).Nodup)
    (hface : ∀ f, geom.region f ⊆ convexHull ℝ (faceVertices geom f : Set Plane))
    (halternate : ∀ f, AntipodalPairsAlternate geom f) :
    ∃ a ∈ assignments g, ∀ f : Fin g.faces.length,
      FaceModelRealized geom f (selectedModel (modelTable g) a f.val) ∧
        FaceModelHullExtreme geom f (selectedModel (modelTable g) a f.val) := by
  obtain ⟨a, ha, hmodels⟩ := exists_realized_strict_assignment_of_alternating_faces
    geom hnodup hface halternate
  exact ⟨a, ha, fun f => ⟨(hmodels f).1, (hmodels f).2.1⟩⟩

/-- Affine charts identifying original planar face labels with their
spatial vertices transfer the proved planar hull inclusions to the exact
`LocalHullOmissions` input of the global-hull exclusion theorem. The charts
need not be assumed isometries for this convex-hull implication. -/
theorem localHullOmissions_of_affine_charts {g : Incidence}
    (geom : FaceGeometry g) (table : List (List Model)) (a : Assignment)
    (point : Nat → Space) (chart : Fin g.faces.length → Plane →ᵃ[ℝ] Space)
    (hchart : ∀ f v, v ∈ g.faces.getD f.val [] → chart f (geom.vertex f v) = point v)
    (hbounded : ∀ f : Fin g.faces.length, ∀ v ∈ g.faces.getD f.val [], v < g.vertices)
    (hreal : ∀ f : Fin g.faces.length,
      FaceModelRealized geom f (selectedModel table a f.val)) :
    LocalHullOmissions g table a point := by
  intro i hi
  let f : Fin g.faces.length := ⟨i, List.mem_range.mp hi⟩
  let m := selectedModel table a i
  have hr : FaceModelRealized geom f m := hreal f
  refine ⟨fun v hv => hbounded f v (hr.2.1 v hv), ?_⟩
  intro v hv
  obtain ⟨hvcycle, hvnot, hvhull⟩ := hr.2.2 v hv
  refine ⟨hbounded f v hvcycle, hvnot, ?_⟩
  have himage : chart f '' (geom.vertex f '' (m.hull.toFinset : Set Nat)) =
      point '' (m.hull.toFinset : Set Nat) := by
    ext p
    constructor
    · rintro ⟨q, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w, hw, (hchart f w (hr.2.1 w (List.mem_toFinset.mp hw))).symm⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨geom.vertex f w, ⟨w, hw, rfl⟩,
        hchart f w (hr.2.1 w (List.mem_toFinset.mp hw))⟩
  have hmap := Set.mem_image_of_mem (chart f) hvhull
  rw [(chart f).image_convexHull, himage, hchart f v hvcycle] at hmap
  exact hmap

/-- Complete model-selection/global-hull bridge. Under the explicit
boundary-order input, bounded original labels and affine face charts,
distinct spatial vertices spanning three dimensions select a supported
assignment for which the global-hull rejection is impossible. No model
index, local omission axiom, or rejection-soundness premise is required. -/
theorem exists_supported_assignment_not_hullExcluded_of_affine_charts
    {g : Incidence} (geom : FaceGeometry g)
    (hnodup : ∀ f : Fin g.faces.length, (g.faces.getD f.val []).Nodup)
    (hface : ∀ f, geom.region f ⊆ convexHull ℝ (faceVertices geom f : Set Plane))
    (halternate : ∀ f, AntipodalPairsAlternate geom f)
    (point : Nat → Space) (chart : Fin g.faces.length → Plane →ᵃ[ℝ] Space)
    (hchart : ∀ f v, v ∈ g.faces.getD f.val [] → chart f (geom.vertex f v) = point v)
    (hbounded : ∀ f : Fin g.faces.length, ∀ v ∈ g.faces.getD f.val [], v < g.vertices)
    (hinjective : Set.InjOn point (Finset.range g.vertices : Set Nat))
    (hspan : affineSpan ℝ (point '' (Finset.range g.vertices : Set Nat)) = ⊤) :
    ∃ a ∈ assignments g, ModelsGeometricallySupported geom (modelTable g) a ∧
      LocalHullOmissions g (modelTable g) a point ∧
      ¬ HullExcluded g (modelTable g) a := by
  obtain ⟨a, ha, hreal⟩ :=
    exists_realized_assignment_of_alternating_faces geom hnodup hface halternate
  have hlocal := localHullOmissions_of_affine_charts geom (modelTable g) a
    point chart hchart hbounded hreal
  exact ⟨a, ha, fun f => (hreal f).1, hlocal,
    not_hullExcluded_of_local_hulls hinjective hspan hlocal⟩

end Minima

end Ununfoldability.Vertex

end
