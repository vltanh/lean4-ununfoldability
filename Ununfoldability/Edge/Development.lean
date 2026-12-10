module

public import Ununfoldability.Edge.Definitions
public import Ununfoldability.Edge.Certificate

@[expose] public section

/-!
# Interval interpretation of the canonical developments

The interval program below follows `childPoint`, `extendFace`, and `develop`
operation for operation. Its inputs are a rational parameter cell and four
square-root enclosures. The soundness proof is an induction on the same recursion
as the real development. Outward rounding happens only after the two new vertex
coordinates are computed; it has a proved containment rule.

`RowChecked` is a decidable proposition involving rational data. The theorem
`row_not_nonOverlapping` turns that proposition into overlap of the actual real
canonical development for every real parameter in the cell.
-/

namespace Ununfoldability.Development

open Ununfoldability.Interval

abbrev BoxPlacement := Vertex → PointBox

/-- One parameter cell, together with a root enclosure for each lateral face.
The root for a face encloses the square root of its cross-product radicand;
`CoefficientsChecked` verifies it for every legal parent of that face. -/
structure CellCoefficients where
  range : Box
  roots : Fin 4 → Box

/-- A harmless value is assigned to the base, which is never attached as a
child. The four lateral values agree with the vertex/face numbering. -/
def rootBox (c : CellCoefficients) (f : Face) : Box :=
  match f.val with
  | 0 => singleton 0
  | 1 => c.roots 0
  | 2 => c.roots 1
  | 3 => c.roots 2
  | _ => c.roots 3

def lengthBox (range : Box) (a b : Vertex) : Box :=
  add (singleton (lenCoeff a b).1) (mul (singleton (lenCoeff a b).2) range)

def radBox (range : Box) (pf cf : Face) : Box :=
  add (singleton (hingeU pf cf)) (mul (singleton (hingeV pf cf)) range)

/-- The finite rational conditions needed by every lateral attachment.
No statement about a real square root is assumed here. -/
def CoefficientsChecked (c : CellCoefficients) : Prop :=
  ∀ pf cf : Face, adjacent pf cf → cf ≠ 0 →
    let h := hinge pf cf
    0 < (lengthBox c.range h.1 h.2.1).lo ∧
      SqrtBoxChecked (radBox c.range pf cf) (rootBox c cf)

instance (c : CellCoefficients) : Decidable (CoefficientsChecked c) := by
  unfold CoefficientsChecked
  infer_instance

def alphaBox (c : CellCoefficients) (pf cf : Face) : Box :=
  let h := hinge pf cf
  let lab := lengthBox c.range h.1 h.2.1
  divPositive
    (sub (add lab (lengthBox c.range h.1 h.2.2))
      (lengthBox c.range h.2.1 h.2.2))
    (mul (singleton 2) lab)

def sigmaBox (c : CellCoefficients) (pf cf : Face) : Box :=
  let h := hinge pf cf
  divPositive (rootBox c cf) (lengthBox c.range h.1 h.2.1)

/-- The interval counterpart of `childPoint`, including outward rounding on
its two output coordinates. -/
def childPointBox (c : CellCoefficients) (pf cf : Face)
    (old : BoxPlacement) : PointBox :=
  let h := hinge pf cf
  let a := h.1
  let b := h.2.1
  let alpha := alphaBox c pf cf
  let sigma := sigmaBox c pf cf
  let dx := sub (old b).1 (old a).1
  let dy := sub (old b).2 (old a).2
  (roundBox (2^24)
      (add (add (old a).1 (mul alpha dx)) (mul (mul c.range sigma) dy)),
   roundBox (2^24)
      (sub (add (old a).2 (mul alpha dy)) (mul sigma dx)))

def basePlacementBox (v : Vertex) : PointBox :=
  if v = 4 then pointExact (0, 0)
  else pointExact ((originalVertex v).1, (originalVertex v).2.1)

def extendFaceBox (c : CellCoefficients) (pf cf : Face)
    (old : BoxPlacement) : BoxPlacement :=
  let h := hinge pf cf
  fun v =>
    if v = h.1 then old h.1
    else if v = h.2.1 then old h.2.1
    else if v = h.2.2 then childPointBox c pf cf old
    else pointExact (0, 0)

def boxDevelop (c : CellCoefficients) (p : Parents) : ℕ → Face → BoxPlacement
  | 0, f => if f = 0 then basePlacementBox else fun _ => pointExact (0, 0)
  | n + 1, f =>
    if f = 0 then basePlacementBox
    else extendFaceBox c (parent p f) f (boxDevelop c p n (parent p f))

theorem contains_lengthBox {range : Box} {r : ℝ}
    (hr : Contains range r) (a b : Vertex) :
    Contains (lengthBox range a b) (lenSq r a b) :=
  contains_add (contains_singleton (lenCoeff a b).1)
    (contains_mul (contains_singleton (lenCoeff a b).2) hr)

theorem contains_radBox {range : Box} {r : ℝ}
    (hr : Contains range r) (pf cf : Face) :
    Contains (radBox range pf cf)
      ((hingeU pf cf : ℝ) + (hingeV pf cf : ℝ) * r) :=
  contains_add (contains_singleton (hingeU pf cf))
    (contains_mul (contains_singleton (hingeV pf cf)) hr)

private theorem twice_lower_positive {b : Box} {x : ℝ}
    (hb : Contains b x) (hlo : 0 < b.lo) :
    0 < (mul (singleton 2) b).lo := by
  have hle' : (b.lo : ℝ) ≤ (b.hi : ℝ) := hb.1.trans hb.2
  have hle : b.lo ≤ b.hi := by exact_mod_cast hle'
  have hhi : 0 < b.hi := hlo.trans_le hle
  have htwo : (0 : ℚ) < 2 := by norm_num
  change 0 < min (min (2 * b.lo) (2 * b.hi))
    (min (2 * b.lo) (2 * b.hi))
  exact lt_min (lt_min (mul_pos htwo hlo) (mul_pos htwo hhi))
    (lt_min (mul_pos htwo hlo) (mul_pos htwo hhi))

theorem contains_alphaBox {c : CellCoefficients} {r : ℝ}
    (hr : Contains c.range r) (hc : CoefficientsChecked c)
    {pf cf : Face} (hadj : adjacent pf cf) (hcf : cf ≠ 0) :
    let h := hinge pf cf
    Contains (alphaBox c pf cf)
      ((lenSq r h.1 h.2.1 + lenSq r h.1 h.2.2 - lenSq r h.2.1 h.2.2) /
        (2 * lenSq r h.1 h.2.1)) := by
  let h := hinge pf cf
  have hab := contains_lengthBox hr h.1 h.2.1
  have hac := contains_lengthBox hr h.1 h.2.2
  have hbc := contains_lengthBox hr h.2.1 h.2.2
  have hpos : 0 < (lengthBox c.range h.1 h.2.1).lo := (hc pf cf hadj hcf).1
  apply contains_divPositive
  · exact contains_sub (contains_add hab hac) hbc
  · simpa using contains_mul (contains_singleton (2 : ℚ)) hab
  · exact twice_lower_positive hab hpos

theorem contains_sigmaBox {c : CellCoefficients} {r : ℝ}
    (hr : Contains c.range r) (hc : CoefficientsChecked c)
    {pf cf : Face} (hadj : adjacent pf cf) (hcf : cf ≠ 0) :
    let h := hinge pf cf
    Contains (sigmaBox c pf cf)
      (Real.sqrt ((hingeU pf cf : ℝ) + (hingeV pf cf : ℝ) * r) /
        lenSq r h.1 h.2.1) := by
  exact contains_divPositive
    (contains_sqrtBox (contains_radBox hr pf cf) (hc pf cf hadj hcf).2)
    (contains_lengthBox hr (hinge pf cf).1 (hinge pf cf).2.1)
    (hc pf cf hadj hcf).1

theorem contains_childPointBox {c : CellCoefficients} {r : ℝ}
    (hr : Contains c.range r) (hc : CoefficientsChecked c)
    {pf cf : Face} (hadj : adjacent pf cf) (hcf : cf ≠ 0)
    {oldBox : BoxPlacement} {old : Placement}
    (hold : ∀ v, ContainsPoint (oldBox v) (old v)) :
    ContainsPoint (childPointBox c pf cf oldBox) (childPoint r pf cf old) := by
  let h := hinge pf cf
  have ha := contains_alphaBox hr hc hadj hcf
  have hs := contains_sigmaBox hr hc hadj hcf
  have hdx := contains_sub (hold h.2.1).1 (hold h.1).1
  have hdy := contains_sub (hold h.2.1).2 (hold h.1).2
  constructor
  · exact contains_roundBox
      (contains_add
        (contains_add (hold h.1).1 (contains_mul ha hdx))
        (contains_mul (contains_mul hr hs) hdy)) (by decide)
  · exact contains_roundBox
      (contains_sub
        (contains_add (hold h.1).2 (contains_mul ha hdy))
        (contains_mul hs hdx)) (by decide)

theorem contains_basePlacementBox (v : Vertex) :
    ContainsPoint (basePlacementBox v) (basePlacement v) := by
  unfold basePlacementBox basePlacement
  split_ifs
  · simpa [pointReal] using contains_pointExact (0, 0)
  · exact contains_pointExact ((originalVertex v).1, (originalVertex v).2.1)

theorem contains_extendFaceBox {c : CellCoefficients} {r : ℝ}
    (hr : Contains c.range r) (hc : CoefficientsChecked c)
    {pf cf : Face} (hadj : adjacent pf cf) (hcf : cf ≠ 0)
    {oldBox : BoxPlacement} {old : Placement}
    (hold : ∀ v, ContainsPoint (oldBox v) (old v)) (v : Vertex) :
    ContainsPoint (extendFaceBox c pf cf oldBox v) (extendFace r pf cf old v) := by
  unfold extendFaceBox extendFace
  split_ifs
  · exact hold _
  · exact hold _
  · exact contains_childPointBox hr hc hadj hcf hold
  · simpa [pointReal] using contains_pointExact (0, 0)

/-- Every interval vertex encloses the corresponding real vertex at every
recursion depth. The root-reaching part of `TreeValid` is needed to identify
four steps with a genuine tree net; enclosure itself uses only adjacency. -/
theorem boxDevelop_sound {c : CellCoefficients} {r : ℝ} {p : Parents}
    (ht : TreeValid p) (hc : CoefficientsChecked c) (hr : Contains c.range r) :
    ∀ k f v, ContainsPoint (boxDevelop c p k f v) (develop r p k f v) := by
  intro k
  induction k with
  | zero =>
      intro f v
      by_cases hf : f = 0
      · simpa only [boxDevelop, develop, ite_eq_left hf] using contains_basePlacementBox v
      · simpa [boxDevelop, develop, hf, pointReal] using
          contains_pointExact (0, 0)
  | succ k ih =>
      intro f v
      by_cases hf : f = 0
      · simpa only [boxDevelop, develop, ite_eq_left hf] using contains_basePlacementBox v
      · simpa only [boxDevelop, develop, ite_eq_right hf] using
          contains_extendFaceBox hr hc (ht.1 f hf) hf
            (fun w => ih (parent p f) w) v

/-- The same six triangles as `trianglePoints`, with the base split along AC
only for testing interiors. -/
def triangleBoxes (c : CellCoefficients) (p : Parents) (i : Fin 6) :
    Certificate.BoxTriangle :=
  let vs := triangleVertices i
  let q := boxDevelop c p 4 (triangleOwner i)
  ![q vs.1, q vs.2.1, q vs.2.2]

noncomputable def realTriangle (r : ℝ) (p : Parents) (i : Fin 6) :
    Certificate.RealTriangle :=
  let t := trianglePoints r p i
  ![t.1, t.2.1, t.2.2]

theorem triangleBoxes_sound {c : CellCoefficients} {r : ℝ} {p : Parents}
    (ht : TreeValid p) (hc : CoefficientsChecked c) (hr : Contains c.range r)
    (i : Fin 6) :
    Certificate.TriangleEnclosed (triangleBoxes c p i) (realTriangle r p i) := by
  intro k
  fin_cases k
  · simpa [triangleBoxes, realTriangle, trianglePoints, placedTriangle] using
      boxDevelop_sound ht hc hr 4 (triangleOwner i) (triangleVertices i).1
  · simpa [triangleBoxes, realTriangle, trianglePoints, placedTriangle] using
      boxDevelop_sound ht hc hr 4 (triangleOwner i) (triangleVertices i).2.1
  · simpa [triangleBoxes, realTriangle, trianglePoints, placedTriangle] using
      boxDevelop_sound ht hc hr 4 (triangleOwner i) (triangleVertices i).2.2

/-- A row records two triangles belonging to different faces and a rational
common point. Its only geometric checks are six strict rational bounds. -/
def RowChecked (c : CellCoefficients) (p : Parents) (i j : Fin 6)
    (w : QPoint) : Prop :=
  triangleOwner i ≠ triangleOwner j ∧
    Certificate.CheckedCommon (triangleBoxes c p i) (triangleBoxes c p j) w

instance (c : CellCoefficients) (p : Parents) (i j : Fin 6) (w : QPoint) :
    Decidable (RowChecked c p i j w) := by
  unfold RowChecked
  infer_instance

/-- A checked row supplies a common point in the actual real face interiors. -/
theorem row_common_point {c : CellCoefficients} {r : ℝ} {p : Parents}
    {i j : Fin 6} {w : QPoint}
    (ht : TreeValid p) (hc : CoefficientsChecked c) (hr : Contains c.range r)
    (hrow : RowChecked c p i j w) :
    ∃ x : Point, x ∈ triangleInterior r p i ∧ x ∈ triangleInterior r p j := by
  have hgeom := Certificate.checkedCommon_sound
    (triangleBoxes_sound ht hc hr i) (triangleBoxes_sound ht hc hr j) hrow.2
  refine ⟨pointReal w, ?_, ?_⟩
  · change strictTriangle (trianglePoints r p i).1 (trianglePoints r p i).2.1
      (trianglePoints r p i).2.2 (pointReal w)
    apply Or.inl
    simpa [Certificate.PositiveTriangle, realTriangle,
      Ununfoldability.orient, Interval.orient] using hgeom.1
  · change strictTriangle (trianglePoints r p j).1 (trianglePoints r p j).2.1
      (trianglePoints r p j).2.2 (pointReal w)
    apply Or.inl
    simpa [Certificate.PositiveTriangle, realTriangle,
      Ununfoldability.orient, Interval.orient] using hgeom.2

/-- The semantic certificate theorem used by the finite parameter-cell proof. -/
theorem row_not_nonOverlapping {c : CellCoefficients} {r : ℝ} {p : Parents}
    {i j : Fin 6} {w : QPoint}
    (ht : TreeValid p) (hc : CoefficientsChecked c) (hr : Contains c.range r)
    (hrow : RowChecked c p i j w) :
    ¬ nonOverlapping r p := by
  intro hnon
  obtain ⟨x, hx, hy⟩ := row_common_point ht hc hr hrow
  have hd : Disjoint (triangleInterior r p i) (triangleInterior r p j) :=
    hnon i j hrow.1
  exact Set.disjoint_left.mp hd hx hy

end Ununfoldability.Development
