module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

/-!
# The geometric support-strip construction

This module works with actual subsets of the plane and their topological
interiors. It constructs rigid placements for any sequence of intact faces
equipped with positive-width weak support pairs. The construction preserves
squared Euclidean distances, identifies consecutive exit and entry ports,
and makes the interiors of distinct placed faces disjoint.

The plane is represented by `ℝ × ℝ`. Its usual product topology is the
Euclidean topology; because its default metric is the maximum metric, the
rigidity statement deliberately uses `euclideanSq`, not that default metric.

The theorem is the geometric part of the support-graph argument. It does not
assert that a noncrossing support trail exists for a given polyhedral surface.
-/

namespace Ununfoldability.Vertex

abbrev Plane := ℝ × ℝ

/-- Ordinary squared Euclidean distance, independent of the product metric. -/
def euclideanSq (p q : Plane) : ℝ :=
  (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2

/-- A unit horizontal projection direction. -/
structure SupportDirection where
  x : ℝ
  y : ℝ
  unit : x ^ 2 + y ^ 2 = 1

def SupportDirection.project (d : SupportDirection) (p : Plane) : ℝ :=
  d.x * p.1 + d.y * p.2

/-- The orientation-preserving rotation with first coordinate `project d`. -/
def SupportDirection.rotate (d : SupportDirection) (p : Plane) : Plane :=
  (d.x * p.1 + d.y * p.2, -d.y * p.1 + d.x * p.2)

def SupportDirection.unrotate (d : SupportDirection) (p : Plane) : Plane :=
  (d.x * p.1 - d.y * p.2, d.y * p.1 + d.x * p.2)

theorem SupportDirection.unrotate_rotate (d : SupportDirection) (p : Plane) :
    d.unrotate (d.rotate p) = p := by
  apply Prod.ext
  · dsimp [SupportDirection.rotate, SupportDirection.unrotate]
    linear_combination p.1 * d.unit
  · dsimp [SupportDirection.rotate, SupportDirection.unrotate]
    linear_combination p.2 * d.unit

theorem SupportDirection.rotate_unrotate (d : SupportDirection) (p : Plane) :
    d.rotate (d.unrotate p) = p := by
  apply Prod.ext
  · dsimp [SupportDirection.rotate, SupportDirection.unrotate]
    linear_combination p.1 * d.unit
  · dsimp [SupportDirection.rotate, SupportDirection.unrotate]
    linear_combination p.2 * d.unit

/-- The coordinate rotation is a homeomorphism of the actual plane. -/
def SupportDirection.rotation (d : SupportDirection) : Plane ≃ₜ Plane where
  toFun := d.rotate
  invFun := d.unrotate
  left_inv := d.unrotate_rotate
  right_inv := d.rotate_unrotate
  continuous_toFun := by
    change Continuous (fun p : Plane =>
      (d.x * p.1 + d.y * p.2, -d.y * p.1 + d.x * p.2))
    fun_prop
  continuous_invFun := by
    change Continuous (fun p : Plane =>
      (d.x * p.1 - d.y * p.2, d.y * p.1 + d.x * p.2))
    fun_prop

@[simp] theorem SupportDirection.rotate_fst (d : SupportDirection) (p : Plane) :
    (d.rotate p).1 = d.project p := rfl

theorem SupportDirection.rotate_euclideanSq (d : SupportDirection) (p q : Plane) :
    euclideanSq (d.rotate p) (d.rotate q) = euclideanSq p q := by
  calc
    euclideanSq (d.rotate p) (d.rotate q) =
        (d.x ^ 2 + d.y ^ 2) * euclideanSq p q := by
      dsimp [euclideanSq, SupportDirection.rotate]
      ring
    _ = euclideanSq p q := by rw [d.unit, one_mul]

theorem euclideanSq_translate (p q t : Plane) :
    euclideanSq (p + t) (q + t) = euclideanSq p q := by
  dsimp [euclideanSq]
  ring

theorem euclideanSq_sub_same (p q t : Plane) :
    euclideanSq (p - t) (q - t) = euclideanSq p q := by
  dsimp [euclideanSq]
  ring

/-- The norm used to turn any nonzero projection into a unit direction. -/
noncomputable def directionLength (d : Plane) : ℝ :=
  Real.sqrt (d.1 ^ 2 + d.2 ^ 2)

theorem directionLength_pos {d : Plane} (hd : d ≠ 0) :
    0 < directionLength d := by
  apply Real.sqrt_pos.2
  have h₁ := sq_nonneg d.1
  have h₂ := sq_nonneg d.2
  by_contra h
  have hs : d.1 ^ 2 + d.2 ^ 2 ≤ 0 := le_of_not_gt h
  have hx : d.1 = 0 := by nlinarith
  have hy : d.2 = 0 := by nlinarith
  apply hd
  exact Prod.ext hx hy

/-- Normalization preserves the extrema of a nonzero linear functional. -/
noncomputable def normalizeDirection (d : Plane) (hd : d ≠ 0) : SupportDirection where
  x := d.1 / directionLength d
  y := d.2 / directionLength d
  unit := by
    have hlen := directionLength_pos hd
    have hs : directionLength d ^ 2 = d.1 ^ 2 + d.2 ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg d.1) (sq_nonneg d.2))
    field_simp [ne_of_gt hlen]
    nlinarith

theorem normalizeDirection_project (d : Plane) (hd : d ≠ 0) (p : Plane) :
    (normalizeDirection d hd).project p =
      (d.1 * p.1 + d.2 * p.2) / directionLength d := by
  dsimp [normalizeDirection, SupportDirection.project]
  ring

/-- A face and two original ports supported in a positive-width direction.
No convexity is imposed on the region. Nonunique extrema, hence flat corners
and extra contacts on supporting lines, are allowed. -/
structure WeakSupportFace where
  region : Set Plane
  entry : Plane
  exit : Plane
  direction : SupportDirection
  entry_mem : entry ∈ region
  exit_mem : exit ∈ region
  lower : ∀ p ∈ region, direction.project entry ≤ direction.project p
  upper : ∀ p ∈ region, direction.project p ≤ direction.project exit
  positive_width : direction.project entry < direction.project exit

/-- A nonzero, unnormalized support functional gives the same input data:
normalization changes neither its extrema nor their strict ordering. -/
noncomputable def WeakSupportFace.ofLinear
    (region : Set Plane) (entry exit d : Plane) (hd : d ≠ 0)
    (he : entry ∈ region) (hx : exit ∈ region)
    (hl : ∀ p ∈ region, d.1 * entry.1 + d.2 * entry.2 ≤ d.1 * p.1 + d.2 * p.2)
    (hu : ∀ p ∈ region, d.1 * p.1 + d.2 * p.2 ≤ d.1 * exit.1 + d.2 * exit.2)
    (hw : d.1 * entry.1 + d.2 * entry.2 < d.1 * exit.1 + d.2 * exit.2) :
    WeakSupportFace where
  region := region
  entry := entry
  exit := exit
  direction := normalizeDirection d hd
  entry_mem := he
  exit_mem := hx
  lower p hp := by
    simp only [normalizeDirection_project]
    exact div_le_div_of_nonneg_right (hl p hp) (directionLength_pos hd).le
  upper p hp := by
    simp only [normalizeDirection_project]
    exact div_le_div_of_nonneg_right (hu p hp) (directionLength_pos hd).le
  positive_width := by
    simp only [normalizeDirection_project]
    exact div_lt_div_of_pos_right hw (directionLength_pos hd)

def WeakSupportFace.width (f : WeakSupportFace) : ℝ :=
  f.direction.project f.exit - f.direction.project f.entry

theorem WeakSupportFace.width_pos (f : WeakSupportFace) : 0 < f.width :=
  sub_pos.mpr f.positive_width

/-- Rotate an intact face and translate its entry to the origin. -/
def WeakSupportFace.aligned (f : WeakSupportFace) (p : Plane) : Plane :=
  f.direction.rotate (p - f.entry)

def WeakSupportFace.displacement (f : WeakSupportFace) : Plane :=
  f.aligned f.exit

@[simp] theorem WeakSupportFace.aligned_entry (f : WeakSupportFace) :
    f.aligned f.entry = 0 := by
  simp [WeakSupportFace.aligned, SupportDirection.rotate]

@[simp] theorem WeakSupportFace.displacement_fst (f : WeakSupportFace) :
    f.displacement.1 = f.width := by
  dsimp [WeakSupportFace.displacement, WeakSupportFace.aligned,
    WeakSupportFace.width, SupportDirection.rotate, SupportDirection.project]
  ring

theorem WeakSupportFace.aligned_euclideanSq (f : WeakSupportFace) (p q : Plane) :
    euclideanSq (f.aligned p) (f.aligned q) = euclideanSq p q := by
  rw [WeakSupportFace.aligned, WeakSupportFace.aligned,
    SupportDirection.rotate_euclideanSq, euclideanSq_sub_same]

theorem WeakSupportFace.aligned_bounds (f : WeakSupportFace) {p : Plane}
    (hp : p ∈ f.region) :
    0 ≤ (f.aligned p).1 ∧ (f.aligned p).1 ≤ f.width := by
  have hl := f.lower p hp
  have hu := f.upper p hp
  dsimp [WeakSupportFace.aligned, WeakSupportFace.width,
    SupportDirection.rotate, SupportDirection.project] at *
  constructor <;> linarith

/-- A point of the actual topological interior of a set in a closed vertical
strip lies strictly between its supporting lines. -/
theorem interior_strict_strip {s : Set Plane} {a b : ℝ}
    (h : ∀ p ∈ s, a ≤ p.1 ∧ p.1 ≤ b) {p : Plane}
    (hp : p ∈ interior s) : a < p.1 ∧ p.1 < b := by
  have hsub : s ⊆ (Set.Icc a b ×ˢ (Set.univ : Set ℝ)) := by
    intro q hq
    exact ⟨h q hq, Set.mem_univ _⟩
  have hm := interior_mono hsub hp
  simpa only [interior_prod_eq, interior_Icc, interior_univ,
    Set.mem_prod, Set.mem_Ioo, Set.mem_univ, and_true] using hm

/-- Supporting extrema are strict at every interior point, although the
extrema on the polygon boundary may be nonunique. -/
theorem support_strict_at_interior (d : SupportDirection) {s : Set Plane}
    {entry exit p : Plane}
    (hl : ∀ q ∈ s, d.project entry ≤ d.project q)
    (hu : ∀ q ∈ s, d.project q ≤ d.project exit)
    (hp : p ∈ interior s) :
    d.project entry < d.project p ∧ d.project p < d.project exit := by
  have hrot : d.rotate p ∈ interior (d.rotate '' s) :=
    d.rotation.isOpenMap.image_interior_subset s ⟨p, hp, rfl⟩
  apply interior_strict_strip (s := d.rotate '' s) (p := d.rotate p) ?_ hrot
  intro q hq
  rcases hq with ⟨r, hr, rfl⟩
  exact ⟨hl r hr, hu r hr⟩

/-- For a face with nonempty planar interior, a nonconstant support direction
automatically has positive width. This derives the width condition used by
the strip constructor from geometric assumptions. -/
noncomputable def WeakSupportFace.ofInterior
    (region : Set Plane) (entry exit : Plane) (direction : SupportDirection)
    (he : entry ∈ region) (hx : exit ∈ region)
    (hl : ∀ p ∈ region, direction.project entry ≤ direction.project p)
    (hu : ∀ p ∈ region, direction.project p ≤ direction.project exit)
    (hi : (interior region).Nonempty) : WeakSupportFace where
  region := region
  entry := entry
  exit := exit
  direction := direction
  entry_mem := he
  exit_mem := hx
  lower := hl
  upper := hu
  positive_width := by
    rcases hi with ⟨p, hp⟩
    exact lt_trans (support_strict_at_interior direction hl hu hp).1
      (support_strict_at_interior direction hl hu hp).2

/-- Direct geometric input form: nonempty interior and any nonzero weak
support functional suffice; neither unit normalization nor positive width
needs to be supplied by the caller. -/
noncomputable def WeakSupportFace.ofNonzeroInterior
    (region : Set Plane) (entry exit d : Plane) (hd : d ≠ 0)
    (he : entry ∈ region) (hx : exit ∈ region)
    (hl : ∀ p ∈ region, d.1 * entry.1 + d.2 * entry.2 ≤ d.1 * p.1 + d.2 * p.2)
    (hu : ∀ p ∈ region, d.1 * p.1 + d.2 * p.2 ≤ d.1 * exit.1 + d.2 * exit.2)
    (hi : (interior region).Nonempty) : WeakSupportFace :=
  WeakSupportFace.ofInterior region entry exit (normalizeDirection d hd) he hx
    (by
      intro p hp
      simp only [normalizeDirection_project]
      exact div_le_div_of_nonneg_right (hl p hp) (directionLength_pos hd).le)
    (by
      intro p hp
      simp only [normalizeDirection_project]
      exact div_le_div_of_nonneg_right (hu p hp) (directionLength_pos hd).le)
    hi

/-- Place the whole original region by the same rigid map. -/
def WeakSupportFace.placed (f : WeakSupportFace) (anchor : Plane) : Set Plane :=
  (fun p => f.aligned p + anchor) '' f.region

theorem WeakSupportFace.placed_bounds (f : WeakSupportFace) (a : Plane)
    {p : Plane} (hp : p ∈ f.placed a) :
    a.1 ≤ p.1 ∧ p.1 ≤ a.1 + f.width := by
  rcases hp with ⟨q, hq, rfl⟩
  have hb := f.aligned_bounds hq
  dsimp
  constructor <;> linarith [hb.1, hb.2]

theorem WeakSupportFace.placed_interior_bounds (f : WeakSupportFace) (a : Plane)
    {p : Plane} (hp : p ∈ interior (f.placed a)) :
    a.1 < p.1 ∧ p.1 < a.1 + f.width :=
  interior_strict_strip (fun _ hq => f.placed_bounds a hq) hp

/-- Anchor positions along the sequence of support pairs. Any finite prefix
gives the same finite strip construction. -/
def stripAnchor (faces : ℕ → WeakSupportFace) : ℕ → Plane
  | 0 => 0
  | k + 1 => stripAnchor faces k + (faces k).displacement

def stripPlacement (faces : ℕ → WeakSupportFace) (k : ℕ) (p : Plane) : Plane :=
  (faces k).aligned p + stripAnchor faces k

def stripRegion (faces : ℕ → WeakSupportFace) (k : ℕ) : Set Plane :=
  (faces k).placed (stripAnchor faces k)

theorem continuous_stripPlacement (faces : ℕ → WeakSupportFace) (k : ℕ) :
    Continuous (stripPlacement faces k) := by
  unfold stripPlacement WeakSupportFace.aligned SupportDirection.rotate
  fun_prop

theorem stripRegion_connected (faces : ℕ → WeakSupportFace) (k : ℕ)
    (h : IsConnected (faces k).region) : IsConnected (stripRegion faces k) :=
  h.image (stripPlacement faces k) (continuous_stripPlacement faces k).continuousOn

theorem stripPlacement_rigid (faces : ℕ → WeakSupportFace) (k : ℕ) (p q : Plane) :
    euclideanSq (stripPlacement faces k p) (stripPlacement faces k q) =
      euclideanSq p q := by
  unfold stripPlacement
  rw [euclideanSq_translate, WeakSupportFace.aligned_euclideanSq]

@[simp] theorem stripPlacement_entry (faces : ℕ → WeakSupportFace) (k : ℕ) :
    stripPlacement faces k (faces k).entry = stripAnchor faces k := by
  simp [stripPlacement]

@[simp] theorem stripPlacement_exit (faces : ℕ → WeakSupportFace) (k : ℕ) :
    stripPlacement faces k (faces k).exit = stripAnchor faces (k + 1) := by
  simp only [stripPlacement, stripAnchor, WeakSupportFace.displacement]
  exact add_comm _ _

/-- Consecutive faces retain their designated common original vertex. -/
theorem stripPlacement_hinge (faces : ℕ → WeakSupportFace) (k : ℕ) :
    stripPlacement faces k (faces k).exit =
      stripPlacement faces (k + 1) (faces (k + 1)).entry := by
  simp

theorem stripAnchor_step (faces : ℕ → WeakSupportFace) (k : ℕ) :
    (stripAnchor faces (k + 1)).1 =
      (stripAnchor faces k).1 + (faces k).width := by
  simp [stripAnchor]

theorem stripAnchor_strictMono (faces : ℕ → WeakSupportFace) :
    StrictMono (fun k => (stripAnchor faces k).1) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [stripAnchor_step]
  exact lt_add_of_pos_right _ (faces k).width_pos

theorem stripRegion_interior_bounds (faces : ℕ → WeakSupportFace) (k : ℕ)
    {p : Plane} (hp : p ∈ interior (stripRegion faces k)) :
    (stripAnchor faces k).1 < p.1 ∧ p.1 < (stripAnchor faces (k + 1)).1 := by
  have hb := (faces k).placed_interior_bounds (stripAnchor faces k) hp
  rw [stripAnchor_step]
  exact hb

/-- Actual interiors of distinct intact placed faces are disjoint. Weak
support pairs suffice; no strictness at individual boundary vertices is used. -/
theorem stripRegion_interiors_disjoint (faces : ℕ → WeakSupportFace)
    {i j : ℕ} (hij : i ≠ j) :
    Disjoint (interior (stripRegion faces i)) (interior (stripRegion faces j)) := by
  apply Set.disjoint_left.2
  intro p hi hj
  have hbi := stripRegion_interior_bounds faces i hi
  have hbj := stripRegion_interior_bounds faces j hj
  rcases lt_or_gt_of_ne hij with h | h
  · have hstep : i + 1 ≤ j := by omega
    have hsep := (stripAnchor_strictMono faces).monotone hstep
    linarith [hbi.2, hbj.1]
  · have hstep : j + 1 ≤ i := by omega
    have hsep := (stripAnchor_strictMono faces).monotone hstep
    linarith [hbj.2, hbi.1]

/-- Consecutive placed regions really meet at the retained port. -/
theorem stripRegion_hinge_mem (faces : ℕ → WeakSupportFace) (k : ℕ) :
    stripAnchor faces (k + 1) ∈ stripRegion faces k ∩ stripRegion faces (k + 1) := by
  constructor
  · exact ⟨(faces k).exit, (faces k).exit_mem, stripPlacement_exit faces k⟩
  · exact ⟨(faces (k + 1)).entry, (faces (k + 1)).entry_mem,
      stripPlacement_entry faces (k + 1)⟩

/-- If the original faces are connected, every nonempty finite prefix is a
connected planar set. Its connections are the designated retained ports. -/
theorem stripRegion_prefix_connected (faces : ℕ → WeakSupportFace) (n : ℕ)
    (h : ∀ k ≤ n, IsConnected (faces k).region) :
    IsConnected (⋃ k < n + 1, stripRegion faces k) := by
  induction n with
  | zero =>
    simpa using stripRegion_connected faces 0 (h 0 (by omega))
  | succ n ih =>
    rw [Set.biUnion_lt_succ]
    refine IsConnected.union ?_ (ih (fun k hk => h k (by omega)))
      (stripRegion_connected faces (n + 1) (h (n + 1) le_rfl))
    refine ⟨stripAnchor faces (n + 1), ?_, (stripRegion_hinge_mem faces n).2⟩
    exact Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨by omega,
      (stripRegion_hinge_mem faces n).1⟩⟩

/-- A finite positive-width support trail admits rigid placements of all its
intact faces, with retained consecutive ports and disjoint actual interiors.
The following theorem is for a prefix of a supplied sequence; the next theorem
accepts a finite family directly. -/
theorem finite_support_strip (faces : ℕ → WeakSupportFace) (n : ℕ) :
    (∀ k < n, ∀ p q,
      euclideanSq (stripPlacement faces k p) (stripPlacement faces k q) =
        euclideanSq p q) ∧
    (∀ k, k + 1 < n →
      stripPlacement faces k (faces k).exit =
        stripPlacement faces (k + 1) (faces (k + 1)).entry) ∧
    (∀ i < n, ∀ j < n, i ≠ j →
      Disjoint (interior (stripRegion faces i)) (interior (stripRegion faces j))) := by
  exact ⟨fun k _ p q => stripPlacement_rigid faces k p q,
    fun k _ => stripPlacement_hinge faces k,
    fun _ _ _ _ h => stripRegion_interiors_disjoint faces h⟩

/-- Finite-family form of the support-strip theorem. The output contains one
rigid map for each original face, applies that map to the whole input region,
and retains all consecutive designated vertex connections. -/
theorem exists_finite_support_strip {n : ℕ} (faces : Fin n → WeakSupportFace) :
    ∃ place : Fin n → Plane → Plane,
      (∀ i p q, euclideanSq (place i p) (place i q) = euclideanSq p q) ∧
      (∀ i j, i.val + 1 = j.val →
        place i (faces i).exit = place j (faces j).entry) ∧
      (∀ i j, i ≠ j → Disjoint
        (interior (place i '' (faces i).region))
        (interior (place j '' (faces j).region))) := by
  cases n with
  | zero =>
    refine ⟨fun i => Fin.elim0 i, ?_, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
  | succ n =>
    let extended : ℕ → WeakSupportFace := fun k =>
      if h : k < n + 1 then faces ⟨k, h⟩ else faces 0
    have hext (i : Fin (n + 1)) : extended i.val = faces i := by
      simp only [extended, dite_eq_left i.isLt]
    have hregion (i : Fin (n + 1)) : stripRegion extended i.val =
        stripPlacement extended i.val '' (faces i).region := by
      change stripPlacement extended i.val '' (extended i.val).region = _
      rw [hext i]
    refine ⟨fun i => stripPlacement extended i.val, ?_, ?_, ?_⟩
    · intro i p q
      exact stripPlacement_rigid extended i.val p q
    · intro i j hij
      rw [← hext i, ← hext j]
      have hh := stripPlacement_hinge extended i.val
      simpa only [hij] using hh
    · intro i j hij
      have hval : i.val ≠ j.val := by
        intro h
        exact hij (Fin.ext h)
      have hs := stripRegion_interiors_disjoint extended hval
      simpa only [hregion i, hregion j] using hs

end Ununfoldability.Vertex

end
