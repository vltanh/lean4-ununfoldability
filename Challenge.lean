module

public import Mathlib

@[expose] public section

/-!
# The five-face pyramid and its edge developments

Vertices are `A,B,C,D,P`, in that order; faces are `ABCD,PAB,PBC,PCD,PDA`.
The concave quadrilateral is one face. Its auxiliary diagonal `AC` is used
only to describe its interior and is not an admissible cut or hinge.

For `r = t² > 0`, the three-dimensional vertices are `(x,t*y,t*z)` and a
normalized planar point `(X,Y)` represents the physical point `(X,t*Y)`.
Thus normalized planar squared distance is `dx² + r*dy²`. Keeping this
normalization makes the base face independent of the family parameter.

`EdgeUnfoldable` uses the canonical development along a retained dual tree.
`IsRigidTreeNet` separately specifies freely chosen face placements by their
edge lengths and strict sides, without assuming the development formula.
The equivalence of these formulations belongs to the geometry bridge.
-/

namespace Ununfoldability

abbrev Point := ℝ × ℝ
abbrev Vertex := Fin 5
abbrev Face := Fin 5
abbrev Parents := Fin 4 → Face
abbrev Placement := Vertex → Point

/-- Exact unscaled coordinates of `A,B,C,D,P`. -/
def originalVertex (v : Vertex) : ℚ × ℚ × ℚ :=
  match v.val with
  | 0 => (0, 0, 0)
  | 1 => (35, 0, 0)
  | 2 => (29, 1, 0)
  | 3 => (100, 7, 0)
  | _ => (37, 1, 3)

noncomputable def vertex3 (t : ℝ) (v : Vertex) : ℝ × ℝ × ℝ :=
  let q := originalVertex v
  ((q.1 : ℝ), t * (q.2.1 : ℝ), t * (q.2.2 : ℝ))

noncomputable def physicalPoint (t : ℝ) (q : Point) : Point := (q.1, t * q.2)

noncomputable def metricSq (r : ℝ) (a b : Point) : ℝ :=
  (b.1 - a.1)^2 + r * (b.2 - a.2)^2

/-- Compatible oriented face boundaries. -/
def faceVertices (f : Face) : List Vertex :=
  match f.val with
  | 0 => [0, 1, 2, 3]
  | 1 => [1, 0, 4]
  | 2 => [2, 1, 4]
  | 3 => [3, 2, 4]
  | _ => [0, 3, 4]

/-- Each undirected dual edge occurs once. -/
def dualEdges : Finset (Face × Face) :=
  {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 4), (2, 3), (3, 4)}

def adjacent (f g : Face) : Prop :=
  (f, g) ∈ dualEdges ∨ (g, f) ∈ dualEdges

instance (f g : Face) : Decidable (adjacent f g) :=
  inferInstanceAs (Decidable ((f, g) ∈ dualEdges ∨ (g, f) ∈ dualEdges))

/-- The root is absorbing; the four other parents are the finite input. -/
def parent (p : Parents) (f : Face) : Face :=
  match f.val with
  | 0 => 0
  | 1 => p 0
  | 2 => p 1
  | 3 => p 2
  | _ => p 3

/-- Every nonroot parent is adjacent, and all five faces reach the root.
Four iterations suffice for a rooted tree on five vertices. -/
def TreeValid (p : Parents) : Prop :=
  (∀ f : Face, f ≠ 0 → adjacent (parent p f) f) ∧
  ∀ f : Face, (parent p)^[4] f = 0

instance (p : Parents) : Decidable (TreeValid p) :=
  inferInstanceAs (Decidable
    ((∀ f : Face, f ≠ 0 → adjacent (parent p f) f) ∧
      ∀ f : Face, (parent p)^[4] f = 0))

/-- `(a,b,c)` means that the parent boundary runs `a → b` and `c` is
the child's third vertex. Only adjacent pairs with nonroot child are used. -/
def hinge (pf cf : Face) : Vertex × Vertex × Vertex :=
  match pf.val, cf.val with
  | 0, 1 => (0, 1, 4)
  | 0, 2 => (1, 2, 4)
  | 0, 3 => (2, 3, 4)
  | 0, 4 => (3, 0, 4)
  | 1, 2 => (4, 1, 2)
  | 2, 1 => (1, 4, 0)
  | 1, 4 => (0, 4, 3)
  | 4, 1 => (4, 0, 1)
  | 2, 3 => (4, 2, 3)
  | 3, 2 => (2, 4, 1)
  | 3, 4 => (4, 3, 0)
  | 4, 3 => (3, 4, 2)
  | _, _ => (0, 1, 4)

/-- Coefficients of squared three-dimensional edge length after scaling. -/
def lenCoeff (a b : Vertex) : ℚ × ℚ :=
  let u := originalVertex a
  let v := originalVertex b
  ((v.1 - u.1)^2, (v.2.1 - u.2.1)^2 + (v.2.2 - u.2.2)^2)

noncomputable def lenSq (r : ℝ) (a b : Vertex) : ℝ :=
  ((lenCoeff a b).1 : ℝ) + ((lenCoeff a b).2 : ℝ) * r

/-- The cross product `(b-a) × (c-a)` in the original rational coordinates. -/
def crossOriginal (a b c : Vertex) : ℚ × ℚ × ℚ :=
  let x := originalVertex a
  let y := originalVertex b
  let z := originalVertex c
  let ux := y.1 - x.1
  let uy := y.2.1 - x.2.1
  let uz := y.2.2 - x.2.2
  let vx := z.1 - x.1
  let vy := z.2.1 - x.2.1
  let vz := z.2.2 - x.2.2
  (uy * vz - uz * vy, uz * vx - ux * vz, ux * vy - uy * vx)

def hingeU (pf cf : Face) : ℚ :=
  let h := hinge pf cf
  let w := crossOriginal h.1 h.2.1 h.2.2
  w.2.1^2 + w.2.2^2

def hingeV (pf cf : Face) : ℚ :=
  let h := hinge pf cf
  let w := crossOriginal h.1 h.2.1 h.2.2
  w.1^2

noncomputable def basePlacement (v : Vertex) : Point :=
  if v = 4 then (0, 0)
  else ((originalVertex v).1, (originalVertex v).2.1)

/-- The outward placement of the child's third vertex, in normalized planar
coordinates. Its coefficients come from the actual three-dimensional edges. -/
noncomputable def childPoint (r : ℝ) (pf cf : Face) (old : Placement) : Point :=
  let h := hinge pf cf
  let a := h.1
  let b := h.2.1
  let c := h.2.2
  let lab := lenSq r a b
  let alpha := (lab + lenSq r a c - lenSq r b c) / (2 * lab)
  let sigma := Real.sqrt ((hingeU pf cf : ℝ) + (hingeV pf cf : ℝ) * r) / lab
  let dx := (old b).1 - (old a).1
  let dy := (old b).2 - (old a).2
  ((old a).1 + alpha * dx + r * sigma * dy,
   (old a).2 + alpha * dy - sigma * dx)

noncomputable def extendFace (r : ℝ) (pf cf : Face) (old : Placement) : Placement :=
  let h := hinge pf cf
  fun v =>
    if v = h.1 then old h.1
    else if v = h.2.1 then old h.2.1
    else if v = h.2.2 then childPoint r pf cf old
    else (0, 0)

/-- Four recursive steps suffice for every valid parent function. Intermediate
values at insufficient depth are deliberately inert and are never the net. -/
noncomputable def develop (r : ℝ) (p : Parents) : ℕ → Face → Placement
  | 0, f => if f = 0 then basePlacement else fun _ => (0, 0)
  | n + 1, f =>
    if f = 0 then basePlacement
    else extendFace r (parent p f) f (develop r p n (parent p f))

def triangleVertices (i : Fin 6) : Vertex × Vertex × Vertex :=
  match i.val with
  | 0 => (0, 1, 2)
  | 1 => (0, 2, 3)
  | 2 => (1, 0, 4)
  | 3 => (2, 1, 4)
  | 4 => (3, 2, 4)
  | _ => (0, 3, 4)

def triangleOwner (i : Fin 6) : Face :=
  match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | _ => 4

noncomputable def orient (a b c : Point) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Open triangle interior, using consistently signed strict halfplanes.
Both orientations are accepted; a degenerate triangle has empty interior. -/
noncomputable def strictTriangle (a b c x : Point) : Prop :=
  (0 < orient a b x ∧ 0 < orient b c x ∧ 0 < orient c a x) ∨
  (orient a b x < 0 ∧ orient b c x < 0 ∧ orient c a x < 0)

noncomputable def placedTriangle (net : Face → Placement) (i : Fin 6) : Point × Point × Point :=
  let vs := triangleVertices i
  let q := net (triangleOwner i)
  (q vs.1, q vs.2.1, q vs.2.2)

noncomputable def placedInterior (net : Face → Placement) (i : Fin 6) : Set Point :=
  let q := placedTriangle net i
  {x | strictTriangle q.1 q.2.1 q.2.2 x}

noncomputable def trianglePoints (r : ℝ) (p : Parents) (i : Fin 6) : Point × Point × Point :=
  placedTriangle (develop r p 4) i

noncomputable def triangleInterior (r : ℝ) (p : Parents) (i : Fin 6) : Set Point :=
  placedInterior (develop r p 4) i

/-- Only triangles belonging to different original faces are compared. -/
noncomputable def NetNonOverlapping (net : Face → Placement) : Prop :=
  ∀ i j : Fin 6, triangleOwner i ≠ triangleOwner j →
    Disjoint (placedInterior net i) (placedInterior net j)

noncomputable def nonOverlapping (r : ℝ) (p : Parents) : Prop :=
  NetNonOverlapping (develop r p 4)

noncomputable def EdgeUnfoldable (r : ℝ) : Prop :=
  ∃ p : Parents, TreeValid p ∧ nonOverlapping r p

/-- A rigid tree net is given by free per-face coordinates, constrained only
by gluing, the three squared edge lengths, and the outward side of each hinge.
Coordinates outside a face are zero solely to make its encoding unique. -/
noncomputable def IsRigidTreeNet (r : ℝ) (p : Parents) (net : Face → Placement) : Prop :=
  net 0 = basePlacement ∧
  ∀ f : Face, f ≠ 0 →
    let pf := parent p f
    let h := hinge pf f
    let a := h.1
    let b := h.2.1
    let c := h.2.2
    net f a = net pf a ∧
    net f b = net pf b ∧
    metricSq r (net f a) (net f b) = lenSq r a b ∧
    metricSq r (net f a) (net f c) = lenSq r a c ∧
    metricSq r (net f b) (net f c) = lenSq r b c ∧
    orient (net f a) (net f b) (net f c) < 0 ∧
    ∀ v : Vertex, v ≠ a → v ≠ b → v ≠ c → net f v = (0, 0)

noncomputable def RigidEdgeUnfoldable (r : ℝ) : Prop :=
  ∃ p : Parents, TreeValid p ∧
    ∃ net : Face → Placement, IsRigidTreeNet r p net ∧ NetNonOverlapping net

theorem orient_cycle (a b c : Point) : orient a b c = orient b c a := by
  unfold orient
  ring

theorem orient_sum (a b c x : Point) :
    orient a b x + orient b c x + orient c a x = orient a b c := by
  unfold orient
  ring

theorem strictTriangle_of_pos {a b c x : Point}
    (hab : 0 < orient a b x) (hbc : 0 < orient b c x)
    (hca : 0 < orient c a x) : strictTriangle a b c x :=
  Or.inl ⟨hab, hbc, hca⟩

theorem strictTriangle_of_neg {a b c x : Point}
    (hab : orient a b x < 0) (hbc : orient b c x < 0)
    (hca : orient c a x < 0) : strictTriangle a b c x :=
  Or.inr ⟨hab, hbc, hca⟩

theorem strictTriangle_nondegenerate {a b c x : Point}
    (hx : strictTriangle a b c x) : orient a b c ≠ 0 := by
  have hs := orient_sum a b c x
  rcases hx with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ <;> intro h <;> linarith

@[simp] theorem parent_root (p : Parents) : parent p 0 = 0 := rfl

@[simp] theorem develop_root (r : ℝ) (p : Parents) (n : ℕ) :
    develop r p n 0 = basePlacement := by
  cases n <;> simp [develop]

end Ununfoldability

namespace Ununfoldability

/-- Deliberate Challenge hole. The Solution excludes every free rigid tree net
of the five original integer-coordinate faces, with ABCD kept intact. -/
theorem edgeCounterexample : ¬ RigidEdgeUnfoldable 1 := by
  sorry

/-- Deliberate Challenge hole for the complete positive real parameter range. -/
theorem family_edgeCounterexample (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    ¬ RigidEdgeUnfoldable r := by
  sorry

end Ununfoldability
