module

public import Ununfoldability.Vertex.PolygonRegionTools
public import Ununfoldability.Vertex.SevenFaceSpatial

@[expose] public section

noncomputable section

/-!
# Actual simple polygon disks in the seven-face example

The kite and base are first certified in rational coordinates, then
transported by invertible vertical scalings. The pentagon already has
rational coordinates. Filled regions, interiors, frontiers, boundary
segments, and hull containment are proved explicitly. Uncompiled draft.
-/

namespace Ununfoldability.Vertex.SevenFace

open Set

def kiteCycle : List Nat := [0, 1, 2, 3]
def pentagonCycle : List Nat := [0, 1, 2, 3, 4]
def baseCycle : List Nat := [0, 1, 2]

def unitKitePoint : Nat → Plane
  | 0 => (0, 4) | 1 => (-5, -1) | 2 => (0, 0) | 3 => (5, -1) | _ => 0

def pentagonPoint : Nat → Plane
  | 0 => (-13, -9) | 1 => (9, -9) | 2 => (0, 0)
  | 3 => (-2, -8) | 4 => (-4, 0) | _ => 0

def unitBasePoint : Nat → Plane
  | 0 => (0, 0) | 1 => (22, 0) | 2 => (11, 11) | _ => 0

def unitKiteLeftRows : Fin 3 → PlaneHalfspace :=
  ![⟨1, 1, 4⟩, ⟨-1, 1, 4⟩, ⟨-1, -5, 0⟩]

def unitKiteRightRows : Fin 3 → PlaneHalfspace :=
  ![⟨1, 1, 4⟩, ⟨-1, 1, 4⟩, ⟨1, -5, 0⟩]

def unitKiteRegion : Set Plane :=
  halfspaceRegion unitKiteLeftRows ∪ halfspaceRegion unitKiteRightRows

def pentagonChamberLeftRows : Fin 4 → PlaneHalfspace :=
  ![⟨0, -1, 9⟩, ⟨1, 1, 0⟩, ⟨-1, 1, 4⟩, ⟨4, 1, -16⟩]

def pentagonChamberRightRows : Fin 4 → PlaneHalfspace :=
  ![⟨0, -1, 9⟩, ⟨1, 1, 0⟩, ⟨-1, 1, 4⟩, ⟨-4, 1, 0⟩]

def unitBaseRows : Fin 3 → PlaneHalfspace :=
  ![⟨0, -1, 0⟩, ⟨-1, 1, 0⟩, ⟨1, 1, 22⟩]

def unitBaseRegion : Set Plane := halfspaceRegion unitBaseRows

theorem mem_unitKiteRegion_iff (p : Plane) :
    p ∈ unitKiteRegion ↔ p.1 + p.2 ≤ 4 ∧ -p.1 + p.2 ≤ 4 ∧
      (-p.1 - 5 * p.2 ≤ 0 ∨ p.1 - 5 * p.2 ≤ 0) := by
  simp [unitKiteRegion, halfspaceRegion, unitKiteLeftRows, unitKiteRightRows,
    Fin.forall_fin_succ]
  all_goals
    constructor
    · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩)
      · exact ⟨h0, h1, Or.inl (by linarith)⟩
      · exact ⟨h0, h1, Or.inr (by linarith)⟩
    · rintro ⟨h0, h1, h2 | h2⟩
      · exact Or.inl ⟨h0, h1, by linarith⟩
      · exact Or.inr ⟨h0, h1, by linarith⟩

theorem pentagonRegion_eq_chambers : pentagonRegion =
    halfspaceRegion pentagonChamberLeftRows ∪ halfspaceRegion pentagonChamberRightRows := by
  ext p
  rw [mem_pentagonRegion_iff]
  simp only [Set.mem_union]
  simp [halfspaceRegion, pentagonChamberLeftRows, pentagonChamberRightRows,
    Fin.forall_fin_succ]
  all_goals
    constructor
    · rintro ⟨h0, h1, h2, h3 | h3⟩
      · exact Or.inr ⟨by linarith, h1, by linarith, by linarith⟩
      · exact Or.inl ⟨by linarith, h1, by linarith, h3⟩
    · rintro (⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩)
      · exact ⟨by linarith, h1, by linarith, Or.inr h3⟩
      · exact ⟨by linarith, h1, by linarith, Or.inl (by linarith)⟩

theorem mem_unitBaseRegion_iff (p : Plane) :
    p ∈ unitBaseRegion ↔ 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 + p.2 ≤ 22 := by
  simp [unitBaseRegion, halfspaceRegion, unitBaseRows, Fin.forall_fin_succ]
  all_goals constructor <;> rintro ⟨h0, h1, h2⟩ <;>
      exact ⟨by linarith, by linarith, h2⟩

theorem unitKiteRegion_closed : IsClosed unitKiteRegion :=
  (halfspaceRegion_closed _).union (halfspaceRegion_closed _)

theorem unitBaseRegion_closed : IsClosed unitBaseRegion := halfspaceRegion_closed _

theorem unitKiteLeft_regularClosed : closure (interior (halfspaceRegion unitKiteLeftRows)) =
    halfspaceRegion unitKiteLeftRows := by
  apply halfspaceRegion_regularClosed unitKiteLeftRows (p := (0, 1))
  intro i
  fin_cases i <;> norm_num [unitKiteLeftRows]

theorem unitKiteRight_regularClosed : closure (interior (halfspaceRegion unitKiteRightRows)) =
    halfspaceRegion unitKiteRightRows := by
  apply halfspaceRegion_regularClosed unitKiteRightRows (p := (0, 1))
  intro i
  fin_cases i <;> norm_num [unitKiteRightRows]

theorem unitKiteRegion_regularClosed : closure (interior unitKiteRegion) = unitKiteRegion :=
  regularClosed_union (halfspaceRegion_closed _) (halfspaceRegion_closed _)
    unitKiteLeft_regularClosed unitKiteRight_regularClosed

theorem pentagonChamberLeft_regularClosed :
    closure (interior (halfspaceRegion pentagonChamberLeftRows)) =
      halfspaceRegion pentagonChamberLeftRows := by
  apply halfspaceRegion_regularClosed pentagonChamberLeftRows (p := (-2, -26 / 3))
  intro i
  fin_cases i <;> norm_num [pentagonChamberLeftRows]

theorem pentagonChamberRight_regularClosed :
    closure (interior (halfspaceRegion pentagonChamberRightRows)) =
      halfspaceRegion pentagonChamberRightRows := by
  apply halfspaceRegion_regularClosed pentagonChamberRightRows (p := (-2, -26 / 3))
  intro i
  fin_cases i <;> norm_num [pentagonChamberRightRows]

theorem unitBaseRegion_regularClosed : closure (interior unitBaseRegion) = unitBaseRegion := by
  apply halfspaceRegion_regularClosed unitBaseRows (p := (11, 1))
  intro i
  fin_cases i <;> norm_num [unitBaseRows]

theorem unitKiteRegion_interior_connected : IsConnected (interior unitKiteRegion) := by
  apply interior_union_connected_of_convex_chambers
    (halfspaceRegion_convex _) (halfspaceRegion_convex _)
    unitKiteLeft_regularClosed unitKiteRight_regularClosed
  refine ⟨(0, 1), ?_, ?_⟩
  · apply mem_interior_halfspaceRegion_of_strict
    intro i
    fin_cases i <;> norm_num [unitKiteLeftRows]
  · apply mem_interior_halfspaceRegion_of_strict
    intro i
    fin_cases i <;> norm_num [unitKiteRightRows]

theorem pentagonRegion_interior_connected : IsConnected (interior pentagonRegion) := by
  rw [pentagonRegion_eq_chambers]
  apply interior_union_connected_of_convex_chambers
    (halfspaceRegion_convex _) (halfspaceRegion_convex _)
    pentagonChamberLeft_regularClosed pentagonChamberRight_regularClosed
  refine ⟨(-2, -26 / 3), ?_, ?_⟩
  · apply mem_interior_halfspaceRegion_of_strict
    intro i
    fin_cases i <;> norm_num [pentagonChamberLeftRows]
  · apply mem_interior_halfspaceRegion_of_strict
    intro i
    fin_cases i <;> norm_num [pentagonChamberRightRows]

theorem unitBaseRegion_interior_connected : IsConnected (interior unitBaseRegion) := by
  apply (halfspaceRegion_convex unitBaseRows).interior.isConnected
  refine ⟨(11, 1), ?_⟩
  apply mem_interior_halfspaceRegion_of_strict
  intro i
  fin_cases i <;> norm_num [unitBaseRows]

theorem mem_interior_unitKiteRegion_iff (p : Plane) :
    p ∈ interior unitKiteRegion ↔ p.1 + p.2 < 4 ∧ -p.1 + p.2 < 4 ∧
      (-p.1 - 5 * p.2 < 0 ∨ p.1 - 5 * p.2 < 0) := by
  constructor
  · intro hp
    have h0 := interior_lt_vertical_bound (fun x => 4 - x)
      (fun q hq => by have h := (mem_unitKiteRegion_iff q).mp hq; linarith [h.1]) hp
    have h1 := interior_lt_vertical_bound (fun x => 4 + x)
      (fun q hq => by have h := (mem_unitKiteRegion_iff q).mp hq; linarith [h.2.1]) hp
    have hbound : ∀ q ∈ unitKiteRegion, -|q.1| / 5 ≤ q.2 := by
      intro q hq
      rcases ((mem_unitKiteRegion_iff q).mp hq).2.2 with h | h
      · linarith [le_abs_self q.1]
      · linarith [neg_le_abs q.1]
    have h2 := vertical_bound_lt_interior (fun x => -|x| / 5) hbound hp
    refine ⟨by linarith, by linarith, ?_⟩
    rcases le_total 0 p.1 with hx | hx
    · rw [abs_of_nonneg hx] at h2
      exact Or.inl (by linarith)
    · rw [abs_of_nonpos hx] at h2
      exact Or.inr (by linarith)
  · intro hp
    let U : Set Plane := {q | q.1 + q.2 < 4 ∧ -q.1 + q.2 < 4 ∧
      (-q.1 - 5 * q.2 < 0 ∨ q.1 - 5 * q.2 < 0)}
    have ho : IsOpen U :=
      (isOpen_lt (f := fun q : Plane => q.1 + q.2) (by fun_prop) continuous_const).inter
        ((isOpen_lt (f := fun q : Plane => -q.1 + q.2) (by fun_prop) continuous_const).inter
          ((isOpen_lt (f := fun q : Plane => -q.1 - 5 * q.2) (by fun_prop) continuous_const).union
            (isOpen_lt (f := fun q : Plane => q.1 - 5 * q.2) (by fun_prop) continuous_const)))
    have hsub : U ⊆ unitKiteRegion := by
      rintro q ⟨h0, h1, h2⟩
      exact (mem_unitKiteRegion_iff q).mpr ⟨h0.le, h1.le, h2.imp le_of_lt le_of_lt⟩
    exact interior_maximal hsub ho hp

theorem mem_interior_pentagonRegion_iff (p : Plane) :
    p ∈ interior pentagonRegion ↔ -9 < p.2 ∧ p.1 + p.2 < 0 ∧ p.2 - p.1 < 4 ∧
      (p.2 < 4 * p.1 ∨ 4 * p.1 + p.2 < -16) := by
  constructor
  · intro hp
    have h0 := vertical_bound_lt_interior (fun _ => -9)
      (fun q hq => ((mem_pentagonRegion_iff q).mp hq).1) hp
    have h1 := interior_lt_vertical_bound (fun x => -x)
      (fun q hq => by have h := (mem_pentagonRegion_iff q).mp hq; linarith [h.2.1]) hp
    have h2 := interior_lt_vertical_bound (fun x => x + 4)
      (fun q hq => by have h := (mem_pentagonRegion_iff q).mp hq; linarith [h.2.2.1]) hp
    have hbound : ∀ q ∈ pentagonRegion, q.2 ≤ max (4 * q.1) (-16 - 4 * q.1) := by
      intro q hq
      rcases ((mem_pentagonRegion_iff q).mp hq).2.2.2 with h | h
      · exact h.trans (le_max_left _ _)
      · exact (show q.2 ≤ -16 - 4 * q.1 by linarith).trans (le_max_right _ _)
    have h3 := interior_lt_vertical_bound (fun x => max (4 * x) (-16 - 4 * x)) hbound hp
    refine ⟨h0, by linarith, by linarith, ?_⟩
    rcases lt_max_iff.mp h3 with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rintro ⟨h0, h1, h2, h3⟩
    exact mem_interior_pentagon_of_strict h0 h1 h2 h3

theorem mem_interior_unitBaseRegion_iff (p : Plane) :
    p ∈ interior unitBaseRegion ↔ 0 < p.2 ∧ p.2 < p.1 ∧ p.1 + p.2 < 22 := by
  constructor
  · intro hp
    have h0 := vertical_bound_lt_interior (fun _ => 0)
      (fun q hq => ((mem_unitBaseRegion_iff q).mp hq).1) hp
    have h1 := interior_lt_vertical_bound id
      (fun q hq => ((mem_unitBaseRegion_iff q).mp hq).2.1) hp
    have h2 := interior_lt_vertical_bound (fun x => 22 - x)
      (fun q hq => by have h := (mem_unitBaseRegion_iff q).mp hq; linarith [h.2.2]) hp
    exact ⟨h0, h1, by linarith⟩
  · rintro ⟨h0, h1, h2⟩
    apply mem_interior_halfspaceRegion_of_strict unitBaseRows
    intro i
    fin_cases i <;> dsimp [unitBaseRows] <;> linarith

theorem unitKiteRegion_hull_containment : unitKiteRegion ⊆
    convexHull ℝ (unitKitePoint '' (kiteCycle.toFinset : Set Nat)) := by
  intro p hp
  obtain ⟨h0, h1, h2⟩ := (mem_unitKiteRegion_iff p).mp hp
  have hy : -1 ≤ p.2 := by rcases h2 with h | h <;> linarith
  have hm := three_combo_mem_convexHull
    (S := unitKitePoint '' (kiteCycle.toFinset : Set Nat))
    (p := unitKitePoint 0) (q := unitKitePoint 1) (r := unitKitePoint 3)
    ⟨0, by decide, rfl⟩ ⟨1, by decide, rfl⟩ ⟨3, by decide, rfl⟩
    ((p.2 + 1) / 5) ((4 - p.2 - p.1) / 10) ((4 - p.2 + p.1) / 10)
    (by linarith) (by linarith) (by linarith) (by ring)
  have heq : ((p.2 + 1) / 5) • unitKitePoint 0 +
      ((4 - p.2 - p.1) / 10) • unitKitePoint 1 +
      ((4 - p.2 + p.1) / 10) • unitKitePoint 3 = p := by
    apply Prod.ext <;> norm_num [unitKitePoint] <;> ring
  rwa [heq] at hm

theorem pentagonRegion_hull_containment : pentagonRegion ⊆
    convexHull ℝ (pentagonPoint '' (pentagonCycle.toFinset : Set Nat)) := by
  intro p hp
  change p ∈ (halfspaceRegion pentagonBottomRows ∪ halfspaceRegion pentagonRightRows) ∪
    halfspaceRegion pentagonLeftRows at hp
  rcases hp with (hp | hp) | hp
  · have h0 := hp 0
    have h1 := hp 1
    have h2 := hp 2
    norm_num [pentagonBottomRows] at h0 h1 h2
    have hm := three_combo_mem_convexHull
      (S := pentagonPoint '' (pentagonCycle.toFinset : Set Nat))
      (p := pentagonPoint 0) (q := pentagonPoint 1) (r := pentagonPoint 3)
      ⟨0, by decide, rfl⟩ ⟨1, by decide, rfl⟩ ⟨3, by decide, rfl⟩
      ((-p.1 - 11 * p.2 - 90) / 22) ((p.1 - 11 * p.2 - 86) / 22) (p.2 + 9)
      (by linarith) (by linarith) (by linarith) (by ring)
    have heq : ((-p.1 - 11 * p.2 - 90) / 22) • pentagonPoint 0 +
        ((p.1 - 11 * p.2 - 86) / 22) • pentagonPoint 1 + (p.2 + 9) • pentagonPoint 3 = p := by
      apply Prod.ext <;> norm_num [pentagonPoint] <;> ring
    rwa [heq] at hm
  · have h0 := hp 0
    have h1 := hp 1
    have h2 := hp 2
    norm_num [pentagonRightRows] at h0 h1 h2
    have hm := three_combo_mem_convexHull
      (S := pentagonPoint '' (pentagonCycle.toFinset : Set Nat))
      (p := pentagonPoint 1) (q := pentagonPoint 2) (r := pentagonPoint 3)
      ⟨1, by decide, rfl⟩ ⟨2, by decide, rfl⟩ ⟨3, by decide, rfl⟩
      ((4 * p.1 - p.2) / 45) ((90 + p.1 + 11 * p.2) / 90) (-(p.1 + p.2) / 10)
      (by linarith) (by linarith) (by linarith) (by ring)
    have heq : ((4 * p.1 - p.2) / 45) • pentagonPoint 1 +
        ((90 + p.1 + 11 * p.2) / 90) • pentagonPoint 2 +
        (-(p.1 + p.2) / 10) • pentagonPoint 3 = p := by
      apply Prod.ext <;> norm_num [pentagonPoint] <;> ring
    rwa [heq] at hm
  · have h0 := hp 0
    have h1 := hp 1
    have h2 := hp 2
    norm_num [pentagonLeftRows] at h0 h1 h2
    have hm := three_combo_mem_convexHull
      (S := pentagonPoint '' (pentagonCycle.toFinset : Set Nat))
      (p := pentagonPoint 0) (q := pentagonPoint 3) (r := pentagonPoint 4)
      ⟨0, by decide, rfl⟩ ⟨3, by decide, rfl⟩ ⟨4, by decide, rfl⟩
      ((-16 - 4 * p.1 - p.2) / 45) ((p.1 - p.2 + 4) / 10) ((86 - p.1 + 11 * p.2) / 90)
      (by linarith) (by linarith) (by linarith) (by ring)
    have heq : ((-16 - 4 * p.1 - p.2) / 45) • pentagonPoint 0 +
        ((p.1 - p.2 + 4) / 10) • pentagonPoint 3 +
        ((86 - p.1 + 11 * p.2) / 90) • pentagonPoint 4 = p := by
      apply Prod.ext <;> norm_num [pentagonPoint] <;> ring
    rwa [heq] at hm

theorem unitBaseRegion_hull_containment : unitBaseRegion ⊆
    convexHull ℝ (unitBasePoint '' (baseCycle.toFinset : Set Nat)) := by
  intro p hp
  obtain ⟨h0, h1, h2⟩ := (mem_unitBaseRegion_iff p).mp hp
  have hm := three_combo_mem_convexHull
    (S := unitBasePoint '' (baseCycle.toFinset : Set Nat))
    (p := unitBasePoint 0) (q := unitBasePoint 1) (r := unitBasePoint 2)
    ⟨0, by decide, rfl⟩ ⟨1, by decide, rfl⟩ ⟨2, by decide, rfl⟩
    ((22 - p.1 - p.2) / 22) ((p.1 - p.2) / 22) (p.2 / 11)
    (by linarith) (by linarith) (by linarith) (by ring)
  have heq : ((22 - p.1 - p.2) / 22) • unitBasePoint 0 +
      ((p.1 - p.2) / 22) • unitBasePoint 1 + (p.2 / 11) • unitBasePoint 2 = p := by
    apply Prod.ext <;> norm_num [unitBasePoint] <;> ring
  rwa [heq] at hm

def unitKiteEdgeTest (i : Fin 4) (p : Plane) : Prop := match i.val with
  | 0 => p.2 - p.1 = 4 ∧ -5 ≤ p.1 ∧ p.1 ≤ 0
  | 1 => p.1 - 5 * p.2 = 0 ∧ -5 ≤ p.1 ∧ p.1 ≤ 0
  | 2 => p.1 + 5 * p.2 = 0 ∧ 0 ≤ p.1 ∧ p.1 ≤ 5
  | _ => p.1 + p.2 = 4 ∧ 0 ≤ p.1 ∧ p.1 ≤ 5

theorem unitKiteEdge_iff (i : Fin 4) (p : Plane) :
    p ∈ polygonEdge kiteCycle unitKitePoint i.val ↔ unitKiteEdgeTest i p := by
  fin_cases i
  · constructor
    · rintro ⟨a, b, ha, hb, hab, heq⟩
      have hx := congrArg Prod.fst heq
      have hy := congrArg Prod.snd heq
      norm_num [unitKitePoint, kiteCycle, List.getD_eq_getElem?_getD] at hx hy
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hline, hlo, hhi⟩
      let t : ℝ := (0 - p.1) / 5
      refine ⟨1 - t, t, ?_, ?_, by ring, ?_⟩
      · dsimp [t]
        linarith
      · dsimp [t]
        linarith
      · apply Prod.ext <;> norm_num [t, unitKitePoint, kiteCycle, List.getD_eq_getElem?_getD] <;> linarith
  · constructor
    · rintro ⟨a, b, ha, hb, hab, heq⟩
      have hx := congrArg Prod.fst heq
      have hy := congrArg Prod.snd heq
      norm_num [unitKitePoint, kiteCycle, List.getD_eq_getElem?_getD] at hx hy
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hline, hlo, hhi⟩
      let t : ℝ := (p.1 - (-5)) / 5
      refine ⟨1 - t, t, ?_, ?_, by ring, ?_⟩
      · dsimp [t]
        linarith
      · dsimp [t]
        linarith
      · apply Prod.ext <;> norm_num [t, unitKitePoint, kiteCycle, List.getD_eq_getElem?_getD] <;> linarith
  · constructor
    · rintro ⟨a, b, ha, hb, hab, heq⟩
      have hx := congrArg Prod.fst heq
      have hy := congrArg Prod.snd heq
      norm_num [unitKitePoint, kiteCycle, List.getD_eq_getElem?_getD] at hx hy
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hline, hlo, hhi⟩
      let t : ℝ := (p.1 - 0) / 5
      refine ⟨1 - t, t, ?_, ?_, by ring, ?_⟩
      · dsimp [t]
        linarith
      · dsimp [t]
        linarith
      · apply Prod.ext <;> norm_num [t, unitKitePoint, kiteCycle, List.getD_eq_getElem?_getD] <;> linarith
  · constructor
    · rintro ⟨a, b, ha, hb, hab, heq⟩
      have hx := congrArg Prod.fst heq
      have hy := congrArg Prod.snd heq
      norm_num [unitKitePoint, kiteCycle, List.getD_eq_getElem?_getD] at hx hy
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hline, hlo, hhi⟩
      let t : ℝ := (5 - p.1) / 5
      refine ⟨1 - t, t, ?_, ?_, by ring, ?_⟩
      · dsimp [t]
        linarith
      · dsimp [t]
        linarith
      · apply Prod.ext <;> norm_num [t, unitKitePoint, kiteCycle, List.getD_eq_getElem?_getD] <;> linarith

theorem unitKite_simple_boundary : SimplePolygonBoundary kiteCycle unitKitePoint where
  length_ge_three := by decide
  cycle_nodup := by decide
  vertex_inj := by
    intro u hu v hv heq
    have hu' : u < 4 := by simp [kiteCycle] at hu; omega
    have hv' : v < 4 := by simp [kiteCycle] at hv; omega
    interval_cases u <;> interval_cases v <;> first | rfl | norm_num [unitKitePoint] at heq
  edge_meet := by
    intro i hi j hj hij p hpi hpj
    have hi' : i < 4 := by simpa [kiteCycle] using hi
    have hj' : j < 4 := by simpa [kiteCycle] using hj
    have hpi' := (unitKiteEdge_iff ⟨i, hi'⟩ p).mp hpi
    have hpj' := (unitKiteEdge_iff ⟨j, hj'⟩ p).mp hpj
    interval_cases i <;> interval_cases j <;> norm_num at hij
    all_goals
      dsimp [unitKiteEdgeTest] at hpi' hpj'
      rcases hpi' with ⟨hi0, hi1, hi2⟩
      rcases hpj' with ⟨hj0, hj1, hj2⟩
      first
      | left
        apply Prod.ext <;> norm_num [unitKitePoint, kiteCycle, List.getD_eq_getElem?_getD] <;> linarith
      | right
        apply Prod.ext <;> norm_num [unitKitePoint, kiteCycle, List.getD_eq_getElem?_getD] <;> linarith

def pentagonEdgeTest (i : Fin 5) (p : Plane) : Prop := match i.val with
  | 0 => p.2 = -9 ∧ -13 ≤ p.1 ∧ p.1 ≤ 9
  | 1 => p.1 + p.2 = 0 ∧ 0 ≤ p.1 ∧ p.1 ≤ 9
  | 2 => p.2 - 4 * p.1 = 0 ∧ -2 ≤ p.1 ∧ p.1 ≤ 0
  | 3 => 4 * p.1 + p.2 = -16 ∧ -4 ≤ p.1 ∧ p.1 ≤ -2
  | _ => p.2 - p.1 = 4 ∧ -13 ≤ p.1 ∧ p.1 ≤ -4

theorem pentagonEdge_iff (i : Fin 5) (p : Plane) :
    p ∈ polygonEdge pentagonCycle pentagonPoint i.val ↔ pentagonEdgeTest i p := by
  fin_cases i
  · constructor
    · rintro ⟨a, b, ha, hb, hab, heq⟩
      have hx := congrArg Prod.fst heq
      have hy := congrArg Prod.snd heq
      norm_num [pentagonPoint, pentagonCycle, List.getD_eq_getElem?_getD] at hx hy
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hline, hlo, hhi⟩
      let t : ℝ := (p.1 - (-13)) / 22
      refine ⟨1 - t, t, ?_, ?_, by ring, ?_⟩
      · dsimp [t]
        linarith
      · dsimp [t]
        linarith
      · apply Prod.ext <;> norm_num [t, pentagonPoint, pentagonCycle, List.getD_eq_getElem?_getD] <;> linarith
  · constructor
    · rintro ⟨a, b, ha, hb, hab, heq⟩
      have hx := congrArg Prod.fst heq
      have hy := congrArg Prod.snd heq
      norm_num [pentagonPoint, pentagonCycle, List.getD_eq_getElem?_getD] at hx hy
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hline, hlo, hhi⟩
      let t : ℝ := (9 - p.1) / 9
      refine ⟨1 - t, t, ?_, ?_, by ring, ?_⟩
      · dsimp [t]
        linarith
      · dsimp [t]
        linarith
      · apply Prod.ext <;> norm_num [t, pentagonPoint, pentagonCycle, List.getD_eq_getElem?_getD] <;> linarith
  · constructor
    · rintro ⟨a, b, ha, hb, hab, heq⟩
      have hx := congrArg Prod.fst heq
      have hy := congrArg Prod.snd heq
      norm_num [pentagonPoint, pentagonCycle, List.getD_eq_getElem?_getD] at hx hy
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hline, hlo, hhi⟩
      let t : ℝ := (0 - p.1) / 2
      refine ⟨1 - t, t, ?_, ?_, by ring, ?_⟩
      · dsimp [t]
        linarith
      · dsimp [t]
        linarith
      · apply Prod.ext <;> norm_num [t, pentagonPoint, pentagonCycle, List.getD_eq_getElem?_getD] <;> linarith
  · constructor
    · rintro ⟨a, b, ha, hb, hab, heq⟩
      have hx := congrArg Prod.fst heq
      have hy := congrArg Prod.snd heq
      norm_num [pentagonPoint, pentagonCycle, List.getD_eq_getElem?_getD] at hx hy
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hline, hlo, hhi⟩
      let t : ℝ := ((-2) - p.1) / 2
      refine ⟨1 - t, t, ?_, ?_, by ring, ?_⟩
      · dsimp [t]
        linarith
      · dsimp [t]
        linarith
      · apply Prod.ext <;> norm_num [t, pentagonPoint, pentagonCycle, List.getD_eq_getElem?_getD] <;> linarith
  · constructor
    · rintro ⟨a, b, ha, hb, hab, heq⟩
      have hx := congrArg Prod.fst heq
      have hy := congrArg Prod.snd heq
      norm_num [pentagonPoint, pentagonCycle, List.getD_eq_getElem?_getD] at hx hy
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hline, hlo, hhi⟩
      let t : ℝ := ((-4) - p.1) / 9
      refine ⟨1 - t, t, ?_, ?_, by ring, ?_⟩
      · dsimp [t]
        linarith
      · dsimp [t]
        linarith
      · apply Prod.ext <;> norm_num [t, pentagonPoint, pentagonCycle, List.getD_eq_getElem?_getD] <;> linarith

theorem pentagon_simple_boundary : SimplePolygonBoundary pentagonCycle pentagonPoint where
  length_ge_three := by decide
  cycle_nodup := by decide
  vertex_inj := by
    intro u hu v hv heq
    have hu' : u < 5 := by simp [pentagonCycle] at hu; omega
    have hv' : v < 5 := by simp [pentagonCycle] at hv; omega
    interval_cases u <;> interval_cases v <;> first | rfl | norm_num [pentagonPoint] at heq
  edge_meet := by
    intro i hi j hj hij p hpi hpj
    have hi' : i < 5 := by simpa [pentagonCycle] using hi
    have hj' : j < 5 := by simpa [pentagonCycle] using hj
    have hpi' := (pentagonEdge_iff ⟨i, hi'⟩ p).mp hpi
    have hpj' := (pentagonEdge_iff ⟨j, hj'⟩ p).mp hpj
    interval_cases i <;> interval_cases j <;> norm_num at hij
    all_goals
      dsimp [pentagonEdgeTest] at hpi' hpj'
      rcases hpi' with ⟨hi0, hi1, hi2⟩
      rcases hpj' with ⟨hj0, hj1, hj2⟩
      first
      | left
        apply Prod.ext <;> norm_num [pentagonPoint, pentagonCycle, List.getD_eq_getElem?_getD] <;> linarith
      | right
        apply Prod.ext <;> norm_num [pentagonPoint, pentagonCycle, List.getD_eq_getElem?_getD] <;> linarith

def unitBaseEdgeTest (i : Fin 3) (p : Plane) : Prop := match i.val with
  | 0 => p.2 = 0 ∧ 0 ≤ p.1 ∧ p.1 ≤ 22
  | 1 => p.1 + p.2 = 22 ∧ 11 ≤ p.1 ∧ p.1 ≤ 22
  | _ => p.2 - p.1 = 0 ∧ 0 ≤ p.1 ∧ p.1 ≤ 11

theorem unitBaseEdge_iff (i : Fin 3) (p : Plane) :
    p ∈ polygonEdge baseCycle unitBasePoint i.val ↔ unitBaseEdgeTest i p := by
  fin_cases i
  · constructor
    · rintro ⟨a, b, ha, hb, hab, heq⟩
      have hx := congrArg Prod.fst heq
      have hy := congrArg Prod.snd heq
      norm_num [unitBasePoint, baseCycle, List.getD_eq_getElem?_getD] at hx hy
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hline, hlo, hhi⟩
      let t : ℝ := (p.1 - 0) / 22
      refine ⟨1 - t, t, ?_, ?_, by ring, ?_⟩
      · dsimp [t]
        linarith
      · dsimp [t]
        linarith
      · apply Prod.ext <;> norm_num [t, unitBasePoint, baseCycle, List.getD_eq_getElem?_getD] <;> linarith
  · constructor
    · rintro ⟨a, b, ha, hb, hab, heq⟩
      have hx := congrArg Prod.fst heq
      have hy := congrArg Prod.snd heq
      norm_num [unitBasePoint, baseCycle, List.getD_eq_getElem?_getD] at hx hy
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hline, hlo, hhi⟩
      let t : ℝ := (22 - p.1) / 11
      refine ⟨1 - t, t, ?_, ?_, by ring, ?_⟩
      · dsimp [t]
        linarith
      · dsimp [t]
        linarith
      · apply Prod.ext <;> norm_num [t, unitBasePoint, baseCycle, List.getD_eq_getElem?_getD] <;> linarith
  · constructor
    · rintro ⟨a, b, ha, hb, hab, heq⟩
      have hx := congrArg Prod.fst heq
      have hy := congrArg Prod.snd heq
      norm_num [unitBasePoint, baseCycle, List.getD_eq_getElem?_getD] at hx hy
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hline, hlo, hhi⟩
      let t : ℝ := (11 - p.1) / 11
      refine ⟨1 - t, t, ?_, ?_, by ring, ?_⟩
      · dsimp [t]
        linarith
      · dsimp [t]
        linarith
      · apply Prod.ext <;> norm_num [t, unitBasePoint, baseCycle, List.getD_eq_getElem?_getD] <;> linarith

theorem unitBase_simple_boundary : SimplePolygonBoundary baseCycle unitBasePoint where
  length_ge_three := by decide
  cycle_nodup := by decide
  vertex_inj := by
    intro u hu v hv heq
    have hu' : u < 3 := by simp [baseCycle] at hu; omega
    have hv' : v < 3 := by simp [baseCycle] at hv; omega
    interval_cases u <;> interval_cases v <;> first | rfl | norm_num [unitBasePoint] at heq
  edge_meet := by
    intro i hi j hj hij p hpi hpj
    have hi' : i < 3 := by simpa [baseCycle] using hi
    have hj' : j < 3 := by simpa [baseCycle] using hj
    have hpi' := (unitBaseEdge_iff ⟨i, hi'⟩ p).mp hpi
    have hpj' := (unitBaseEdge_iff ⟨j, hj'⟩ p).mp hpj
    interval_cases i <;> interval_cases j <;> norm_num at hij
    all_goals
      dsimp [unitBaseEdgeTest] at hpi' hpj'
      rcases hpi' with ⟨hi0, hi1, hi2⟩
      rcases hpj' with ⟨hj0, hj1, hj2⟩
      first
      | left
        apply Prod.ext <;> norm_num [unitBasePoint, baseCycle, List.getD_eq_getElem?_getD] <;> linarith
      | right
        apply Prod.ext <;> norm_num [unitBasePoint, baseCycle, List.getD_eq_getElem?_getD] <;> linarith


theorem unitKiteRegion_frontier :
    frontier unitKiteRegion = polygonBoundary kiteCycle unitKitePoint := by
  rw [frontier, unitKiteRegion_closed.closure_eq]
  ext p
  constructor
  · rintro ⟨hp, hni⟩
    obtain ⟨h0, h1, hout⟩ := (mem_unitKiteRegion_iff p).mp hp
    rw [mem_interior_unitKiteRegion_iff] at hni
    by_cases he0 : p.1 + p.2 = 4
    · refine ⟨3, by decide, (unitKiteEdge_iff 3 p).mpr ?_⟩
      refine ⟨he0, by linarith, ?_⟩
      rcases hout with h | h <;> linarith
    by_cases he1 : -p.1 + p.2 = 4
    · refine ⟨0, by decide, (unitKiteEdge_iff 0 p).mpr ?_⟩
      refine ⟨by linarith, ?_, by linarith⟩
      rcases hout with h | h <;> linarith
    have hs0 : p.1 + p.2 < 4 := lt_of_le_of_ne h0 he0
    have hs1 : -p.1 + p.2 < 4 := lt_of_le_of_ne h1 he1
    have hn0 : 0 ≤ -p.1 - 5 * p.2 :=
      le_of_not_gt fun h => hni ⟨hs0, hs1, Or.inl h⟩
    have hn1 : 0 ≤ p.1 - 5 * p.2 :=
      le_of_not_gt fun h => hni ⟨hs0, hs1, Or.inr h⟩
    rcases hout with h | h
    · refine ⟨2, by decide, (unitKiteEdge_iff 2 p).mpr ?_⟩
      exact ⟨by linarith, by linarith, by linarith⟩
    · refine ⟨1, by decide, (unitKiteEdge_iff 1 p).mpr ?_⟩
      exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨i, hi, hp⟩
    have hi' : i < 4 := by simpa [kiteCycle] using hi
    have he := (unitKiteEdge_iff ⟨i, hi'⟩ p).mp hp
    interval_cases i <;> dsimp [unitKiteEdgeTest] at he
    all_goals
      rcases he with ⟨he, hlo, hhi⟩
      constructor
      · apply (mem_unitKiteRegion_iff p).mpr
        first
        | exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩
        | exact ⟨by linarith, by linarith, Or.inr (by linarith)⟩
      · rw [mem_interior_unitKiteRegion_iff]
        rintro ⟨h0, h1, hn | hn⟩ <;> linarith

theorem pentagonRegion_frontier :
    frontier pentagonRegion = polygonBoundary pentagonCycle pentagonPoint := by
  rw [frontier, pentagonRegion_closed.closure_eq]
  ext p
  constructor
  · rintro ⟨hp, hni⟩
    obtain ⟨hb, hr, hl, hout⟩ := (mem_pentagonRegion_iff p).mp hp
    rw [mem_interior_pentagonRegion_iff] at hni
    by_cases heb : p.2 = -9
    · refine ⟨0, by decide, (pentagonEdge_iff 0 p).mpr ?_⟩
      exact ⟨heb, by linarith, by linarith⟩
    by_cases her : p.1 + p.2 = 0
    · refine ⟨1, by decide, (pentagonEdge_iff 1 p).mpr ?_⟩
      refine ⟨her, ?_, by linarith⟩
      rcases hout with h | h <;> linarith
    by_cases hel : p.2 - p.1 = 4
    · refine ⟨4, by decide, (pentagonEdge_iff 4 p).mpr ?_⟩
      refine ⟨hel, by linarith, ?_⟩
      rcases hout with h | h <;> linarith
    have hsb : -9 < p.2 := lt_of_le_of_ne hb (Ne.symm heb)
    have hsr : p.1 + p.2 < 0 := lt_of_le_of_ne hr her
    have hsl : p.2 - p.1 < 4 := lt_of_le_of_ne hl hel
    have hn0 : 4 * p.1 ≤ p.2 :=
      le_of_not_gt fun h => hni ⟨hsb, hsr, hsl, Or.inl h⟩
    have hn1 : -16 ≤ 4 * p.1 + p.2 :=
      le_of_not_gt fun h => hni ⟨hsb, hsr, hsl, Or.inr h⟩
    rcases hout with h | h
    · refine ⟨2, by decide, (pentagonEdge_iff 2 p).mpr ?_⟩
      exact ⟨by linarith, by linarith, by linarith⟩
    · refine ⟨3, by decide, (pentagonEdge_iff 3 p).mpr ?_⟩
      exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨i, hi, hp⟩
    have hi' : i < 5 := by simpa [pentagonCycle] using hi
    have he := (pentagonEdge_iff ⟨i, hi'⟩ p).mp hp
    interval_cases i <;> dsimp [pentagonEdgeTest] at he
    all_goals
      rcases he with ⟨he, hlo, hhi⟩
      constructor
      · apply (mem_pentagonRegion_iff p).mpr
        refine ⟨by linarith, by linarith, by linarith, ?_⟩
        by_cases hright : p.2 ≤ 4 * p.1
        · exact Or.inl hright
        · exact Or.inr (by linarith)
      · rw [mem_interior_pentagonRegion_iff]
        rintro ⟨h0, h1, h2, hn | hn⟩ <;> linarith

theorem unitBaseRegion_frontier :
    frontier unitBaseRegion = polygonBoundary baseCycle unitBasePoint := by
  rw [frontier, unitBaseRegion_closed.closure_eq]
  ext p
  constructor
  · rintro ⟨hp, hni⟩
    obtain ⟨h0, h1, h2⟩ := (mem_unitBaseRegion_iff p).mp hp
    rw [mem_interior_unitBaseRegion_iff] at hni
    by_cases he0 : p.2 = 0
    · refine ⟨0, by decide, (unitBaseEdge_iff 0 p).mpr ?_⟩
      exact ⟨he0, by linarith, by linarith⟩
    by_cases he1 : p.2 = p.1
    · refine ⟨2, by decide, (unitBaseEdge_iff 2 p).mpr ?_⟩
      exact ⟨by linarith, by linarith, by linarith⟩
    have hs0 : 0 < p.2 := lt_of_le_of_ne h0 (Ne.symm he0)
    have hs1 : p.2 < p.1 := lt_of_le_of_ne h1 he1
    have hn : 22 ≤ p.1 + p.2 := le_of_not_gt fun h => hni ⟨hs0, hs1, h⟩
    refine ⟨1, by decide, (unitBaseEdge_iff 1 p).mpr ?_⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨i, hi, hp⟩
    have hi' : i < 3 := by simpa [baseCycle] using hi
    have he := (unitBaseEdge_iff ⟨i, hi'⟩ p).mp hp
    interval_cases i <;> dsimp [unitBaseEdgeTest] at he
    all_goals
      rcases he with ⟨he, hlo, hhi⟩
      constructor
      · exact (mem_unitBaseRegion_iff p).mpr ⟨by linarith, by linarith, by linarith⟩
      · rw [mem_interior_unitBaseRegion_iff]
        rintro ⟨h0, h1, h2⟩
        linarith

def unitKitePolygon : PolygonRegion kiteCycle where
  region := unitKiteRegion
  vertex := unitKitePoint
  simple_boundary := unitKite_simple_boundary
  interior_connected := unitKiteRegion_interior_connected
  closure_interior := unitKiteRegion_regularClosed
  frontier_eq := unitKiteRegion_frontier
  hull_containment := unitKiteRegion_hull_containment

def pentagonPolygon : PolygonRegion pentagonCycle where
  region := pentagonRegion
  vertex := pentagonPoint
  simple_boundary := pentagon_simple_boundary
  interior_connected := pentagonRegion_interior_connected
  closure_interior := pentagonRegion_regularClosed
  frontier_eq := pentagonRegion_frontier
  hull_containment := pentagonRegion_hull_containment

def unitBasePolygon : PolygonRegion baseCycle where
  region := unitBaseRegion
  vertex := unitBasePoint
  simple_boundary := unitBase_simple_boundary
  interior_connected := unitBaseRegion_interior_connected
  closure_interior := unitBaseRegion_regularClosed
  frontier_eq := unitBaseRegion_frontier
  hull_containment := unitBaseRegion_hull_containment

theorem verticalScale_unitKite_image :
    verticalScale kiteHeight (ne_of_gt kiteHeight_pos) '' unitKiteRegion = kiteRegion := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    change (q.1, kiteHeight * q.2) ∈ kiteRegion
    rw [normalized_kite_iff]
    obtain ⟨h0, h1, h2⟩ := (mem_unitKiteRegion_iff q).mp hq
    refine ⟨by linarith, by linarith, ?_⟩
    rcases h2 with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · intro hp
    let q : Plane := (p.1, p.2 / kiteHeight)
    have heq : verticalScale kiteHeight (ne_of_gt kiteHeight_pos) q = p := by
      apply Prod.ext <;> dsimp [q, verticalScale] <;> field_simp [ne_of_gt kiteHeight_pos]
    have hq : (q.1, kiteHeight * q.2) ∈ kiteRegion := by
      change verticalScale kiteHeight (ne_of_gt kiteHeight_pos) q ∈ kiteRegion
      rwa [heq]
    obtain ⟨h0, h1, h2⟩ := (normalized_kite_iff q.1 q.2).mp hq
    refine ⟨q, (mem_unitKiteRegion_iff q).mpr ?_, heq⟩
    refine ⟨by linarith, by linarith, ?_⟩
    rcases h2 with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

theorem unitBaseRegion_eq_hull :
    unitBaseRegion = convexHull ℝ {unitBasePoint 0, unitBasePoint 1, unitBasePoint 2} := by
  have hset : unitBasePoint '' (baseCycle.toFinset : Set Nat) =
      {unitBasePoint 0, unitBasePoint 1, unitBasePoint 2} := by simp [baseCycle]
  apply Set.Subset.antisymm
  · simpa only [hset] using unitBaseRegion_hull_containment
  · apply convexHull_min ?_ (halfspaceRegion_convex unitBaseRows)
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;>
      exact (mem_unitBaseRegion_iff _).mpr (by norm_num [unitBasePoint])

theorem verticalScale_unitBase_image :
    verticalScale rootThree (ne_of_gt rootThree_pos) '' unitBaseRegion = baseRegion := by
  rw [unitBaseRegion_eq_hull]
  change (verticalScale rootThree (ne_of_gt rootThree_pos)).toAffineMap ''
    convexHull ℝ {unitBasePoint 0, unitBasePoint 1, unitBasePoint 2} = baseRegion
  rw [(verticalScale rootThree (ne_of_gt rootThree_pos)).toAffineMap.image_convexHull]
  simp [unitBasePoint, baseRegion, verticalScale_apply, mul_comm]

def kitePolygon : PolygonRegion kiteCycle :=
  (unitKitePolygon.affineImage (verticalScale kiteHeight (ne_of_gt kiteHeight_pos))).copyRegion
    kiteRegion verticalScale_unitKite_image

def basePolygon : PolygonRegion baseCycle :=
  (unitBasePolygon.affineImage (verticalScale rootThree (ne_of_gt rootThree_pos))).copyRegion
    baseRegion verticalScale_unitBase_image

@[simp] theorem kitePolygon_vertex (v : Nat) :
    kitePolygon.vertex v = verticalScale kiteHeight (ne_of_gt kiteHeight_pos) (unitKitePoint v) := rfl

@[simp] theorem basePolygon_vertex (v : Nat) :
    basePolygon.vertex v = verticalScale rootThree (ne_of_gt rootThree_pos) (unitBasePoint v) := rfl

theorem faceCycle_labels_bounded (f : Fin 7) (v : Nat) (hv : v ∈ faceCycle f) : v < 10 := by
  fin_cases f <;> simp [faceCycle, surfaceIncidence] at hv <;> omega

theorem faceVertex_injective (f : Fin 7) :
    Set.InjOn (faceVertex f) ((faceCycle f).toFinset : Set Nat) := by
  intro u hu v hv heq
  have hu' := List.mem_toFinset.mp hu
  have hv' := List.mem_toFinset.mp hv
  apply surfacePoint_injective
    (Finset.mem_range.mpr (faceCycle_labels_bounded f u hu'))
    (Finset.mem_range.mpr (faceCycle_labels_bounded f v hv'))
  rw [← surfaceChart_vertex f u hu', ← surfaceChart_vertex f v hv', heq]

theorem kite_face_index_match (f : Fin 7) (hf : f.val < 3)
    (i : Nat) (hi : i < (faceCycle f).length) :
    faceVertex f ((faceCycle f).getD i 0) = kitePolygon.vertex (kiteCycle.getD i 0) := by
  fin_cases f <;> norm_num at hf
  all_goals
    have hi' : i < 4 := by simpa [faceCycle, surfaceIncidence] using hi
    interval_cases i <;> rw [kitePolygon_vertex] <;>
      apply Prod.ext <;>
        norm_num [faceVertex, faceCycle, surfaceIncidence, kiteCycle, unitKitePoint,
          verticalScale, kiteA, kiteL, kiteR, List.getD_eq_getElem?_getD] <;> ring

theorem pentagon_face_index_match (f : Fin 7) (hf : 3 ≤ f.val) (hf' : f.val < 6)
    (i : Nat) (hi : i < (faceCycle f).length) :
    faceVertex f ((faceCycle f).getD i 0) = pentagonPolygon.vertex (pentagonCycle.getD i 0) := by
  fin_cases f <;> norm_num at hf
  all_goals norm_num at hf'
  all_goals
    have hi' : i < 5 := by simpa [faceCycle, surfaceIncidence] using hi
    interval_cases i <;>
      norm_num [faceVertex, faceCycle, surfaceIncidence, pentagonCycle,
        pentagonPolygon, pentagonPoint, pentagonX, pentagonZ, pentagonW, List.getD_eq_getElem?_getD] <;>
      rfl

theorem base_face_index_match (i : Nat) (hi : i < (faceCycle 6).length) :
    faceVertex 6 ((faceCycle 6).getD i 0) = basePolygon.vertex (baseCycle.getD i 0) := by
  have hi' : i < 3 := by simpa [faceCycle, surfaceIncidence] using hi
  interval_cases i <;> rw [basePolygon_vertex] <;>
    apply Prod.ext <;>
      norm_num [faceVertex, faceCycle, surfaceIncidence, baseCycle, unitBasePoint, verticalScale,
        List.getD_eq_getElem?_getD] <;> ring

/-- The polygon regions on the original label cycles use the point functions of the spatial charts. -/
def surfacePolygon (f : Fin 7) : PolygonRegion (faceCycle f) :=
  match f with
  | ⟨0, _⟩ => kitePolygon.relabel (second := faceCycle 0) (faceVertex 0) rfl (by decide) (faceVertex_injective 0)
      (kite_face_index_match 0 (by decide))
  | ⟨1, _⟩ => kitePolygon.relabel (second := faceCycle 1) (faceVertex 1) rfl (by decide) (faceVertex_injective 1)
      (kite_face_index_match 1 (by decide))
  | ⟨2, _⟩ => kitePolygon.relabel (second := faceCycle 2) (faceVertex 2) rfl (by decide) (faceVertex_injective 2)
      (kite_face_index_match 2 (by decide))
  | ⟨3, _⟩ => pentagonPolygon.relabel (second := faceCycle 3) (faceVertex 3) rfl (by decide) (faceVertex_injective 3)
      (pentagon_face_index_match 3 (by decide) (by decide))
  | ⟨4, _⟩ => pentagonPolygon.relabel (second := faceCycle 4) (faceVertex 4) rfl (by decide) (faceVertex_injective 4)
      (pentagon_face_index_match 4 (by decide) (by decide))
  | ⟨5, _⟩ => pentagonPolygon.relabel (second := faceCycle 5) (faceVertex 5) rfl (by decide) (faceVertex_injective 5)
      (pentagon_face_index_match 5 (by decide) (by decide))
  | ⟨6, _⟩ => basePolygon.relabel (second := faceCycle 6) (faceVertex 6) rfl (by decide) (faceVertex_injective 6)
      base_face_index_match
  | ⟨n + 7, h⟩ => False.elim (by omega)

@[simp] theorem surfacePolygon_region (f : Fin 7) :
    (surfacePolygon f).region = planarRegion f := by fin_cases f <;> rfl

@[simp] theorem surfacePolygon_vertex (f : Fin 7) (v : Nat) :
    (surfacePolygon f).vertex v = faceVertex f v := by fin_cases f <;> rfl

end Ununfoldability.Vertex.SevenFace

end
