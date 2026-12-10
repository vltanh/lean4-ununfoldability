module

public import Mathlib

@[expose] public section

/-!
# Rational interval arithmetic for the unfolding certificate

This file contains the mathematical soundness argument for the finite arithmetic
certificate. Endpoints are rational numbers; the semantics is containment of a
real number. In particular, the rational computations below do not replace the
real coordinates by rounded coordinates.
-/

namespace Ununfoldability.Interval

/-- A closed rational interval. The soundness theorems do not require a separate
well-formedness invariant: any interval containing a real number is nonempty. -/
structure Box where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq, Repr

/-- The semantic interpretation of an interval. -/
def Contains (a : Box) (x : ℝ) : Prop :=
  (a.lo : ℝ) ≤ x ∧ x ≤ (a.hi : ℝ)

def singleton (q : ℚ) : Box := ⟨q, q⟩

def add (a b : Box) : Box := ⟨a.lo + b.lo, a.hi + b.hi⟩

def neg (a : Box) : Box := ⟨-a.hi, -a.lo⟩

def sub (a b : Box) : Box := add a (neg b)

def mul (a b : Box) : Box :=
  ⟨min (min (a.lo * b.lo) (a.lo * b.hi))
      (min (a.hi * b.lo) (a.hi * b.hi)),
   max (max (a.lo * b.lo) (a.lo * b.hi))
      (max (a.hi * b.lo) (a.hi * b.hi))⟩

theorem contains_singleton (q : ℚ) : Contains (singleton q) (q : ℝ) :=
  ⟨le_rfl, le_rfl⟩

theorem contains_add {a b : Box} {x y : ℝ}
    (hx : Contains a x) (hy : Contains b y) :
    Contains (add a b) (x + y) := by
  constructor
  · simpa only [add, Rat.cast_add] using add_le_add hx.1 hy.1
  · simpa only [add, Rat.cast_add] using add_le_add hx.2 hy.2

theorem contains_neg {a : Box} {x : ℝ} (hx : Contains a x) :
    Contains (neg a) (-x) := by
  constructor
  · simpa only [neg, Rat.cast_neg] using neg_le_neg hx.2
  · simpa only [neg, Rat.cast_neg] using neg_le_neg hx.1

theorem contains_sub {a b : Box} {x y : ℝ}
    (hx : Contains a x) (hy : Contains b y) :
    Contains (sub a b) (x - y) := by
  simpa only [sub, sub_eq_add_neg] using contains_add hx (contains_neg hy)

/-- The product of two closed intervals is bounded by its four corner
products. This elementary lemma supplies both sides of the interval rule. -/
private theorem product_bounds
    {a b c d x y l u : ℝ}
    (hax : a ≤ x) (hxb : x ≤ b) (hcy : c ≤ y) (hyd : y ≤ d)
    (hlac : l ≤ a * c) (hlad : l ≤ a * d)
    (hlbc : l ≤ b * c) (hlbd : l ≤ b * d)
    (hacu : a * c ≤ u) (hadu : a * d ≤ u)
    (hbcu : b * c ≤ u) (hbdu : b * d ≤ u) :
    l ≤ x * y ∧ x * y ≤ u := by
  constructor
  · rcases le_total 0 x with hx | hx
    · have hxy : x * c ≤ x * y := mul_le_mul_of_nonneg_left hcy hx
      rcases le_total 0 c with hc | hc
      · exact hlac.trans ((mul_le_mul_of_nonneg_right hax hc).trans hxy)
      · exact hlbc.trans ((mul_le_mul_of_nonpos_right hxb hc).trans hxy)
    · have hxy : x * d ≤ x * y := mul_le_mul_of_nonpos_left hyd hx
      rcases le_total 0 d with hd | hd
      · exact hlad.trans ((mul_le_mul_of_nonneg_right hax hd).trans hxy)
      · exact hlbd.trans ((mul_le_mul_of_nonpos_right hxb hd).trans hxy)
  · rcases le_total 0 x with hx | hx
    · have hxy : x * y ≤ x * d := mul_le_mul_of_nonneg_left hyd hx
      rcases le_total 0 d with hd | hd
      · exact hxy.trans ((mul_le_mul_of_nonneg_right hxb hd).trans hbdu)
      · exact hxy.trans ((mul_le_mul_of_nonpos_right hax hd).trans hadu)
    · have hxy : x * y ≤ x * c := mul_le_mul_of_nonpos_left hcy hx
      rcases le_total 0 c with hc | hc
      · exact hxy.trans ((mul_le_mul_of_nonneg_right hxb hc).trans hbcu)
      · exact hxy.trans ((mul_le_mul_of_nonpos_right hax hc).trans hacu)

theorem contains_mul {a b : Box} {x y : ℝ}
    (hx : Contains a x) (hy : Contains b y) :
    Contains (mul a b) (x * y) := by
  have hll : (mul a b).lo ≤ a.lo * b.lo :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hlh : (mul a b).lo ≤ a.lo * b.hi :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hhl : (mul a b).lo ≤ a.hi * b.lo :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hhh : (mul a b).lo ≤ a.hi * b.hi :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hll' : a.lo * b.lo ≤ (mul a b).hi :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hlh' : a.lo * b.hi ≤ (mul a b).hi :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hhl' : a.hi * b.lo ≤ (mul a b).hi :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hhh' : a.hi * b.hi ≤ (mul a b).hi :=
    (le_max_right _ _).trans (le_max_right _ _)
  apply product_bounds hx.1 hx.2 hy.1 hy.2
  · exact_mod_cast hll
  · exact_mod_cast hlh
  · exact_mod_cast hhl
  · exact_mod_cast hhh
  · exact_mod_cast hll'
  · exact_mod_cast hlh'
  · exact_mod_cast hhl'
  · exact_mod_cast hhh'

/-- Reverse the endpoints when taking a reciprocal. The denominator interval
must have a positive lower endpoint in the soundness theorem below. -/
def reciprocal (a : Box) : Box := ⟨1 / a.hi, 1 / a.lo⟩

def divPositive (a b : Box) : Box := mul a (reciprocal b)

theorem contains_reciprocal {a : Box} {x : ℝ}
    (hx : Contains a x) (h : 0 < a.lo) :
    Contains (reciprocal a) (1 / x) := by
  have hlo : (0 : ℝ) < (a.lo : ℝ) := by exact_mod_cast h
  have hpos : 0 < x := hlo.trans_le hx.1
  constructor
  · simpa only [reciprocal, Rat.cast_div, Rat.cast_one] using
      one_div_le_one_div_of_le hpos hx.2
  · simpa only [reciprocal, Rat.cast_div, Rat.cast_one] using
      one_div_le_one_div_of_le hlo hx.1

theorem contains_divPositive {a b : Box} {x y : ℝ}
    (hx : Contains a x) (hy : Contains b y) (h : 0 < b.lo) :
    Contains (divPositive a b) (x / y) := by
  simpa only [divPositive, div_eq_mul_inv, one_mul] using
    contains_mul hx (contains_reciprocal hy h)

/-- A widening condition, checked entirely in rational arithmetic. -/
def Widens (outer inner : Box) : Prop :=
  outer.lo ≤ inner.lo ∧ inner.hi ≤ outer.hi

instance (outer inner : Box) : Decidable (Widens outer inner) :=
  inferInstanceAs (Decidable (outer.lo ≤ inner.lo ∧ inner.hi ≤ outer.hi))

theorem contains_widen {inner outer : Box} {x : ℝ}
    (hx : Contains inner x) (h : Widens outer inner) : Contains outer x := by
  have hlo : (outer.lo : ℝ) ≤ (inner.lo : ℝ) := by exact_mod_cast h.1
  have hhi : (inner.hi : ℝ) ≤ (outer.hi : ℝ) := by exact_mod_cast h.2
  exact ⟨hlo.trans hx.1, hx.2.trans hhi⟩

/-- Outward rounding to a rational grid. Applying this after each arithmetic
operation prevents denominators from growing through successive divisions. -/
def roundBox (den : ℕ) (a : Box) : Box :=
  ⟨(⌊a.lo * (den : ℚ)⌋ : ℚ) / (den : ℚ),
   (⌈a.hi * (den : ℚ)⌉ : ℚ) / (den : ℚ)⟩

theorem roundBox_widens (a : Box) {den : ℕ} (hd : 0 < den) :
    Widens (roundBox den a) a := by
  have hd' : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hd
  constructor
  · change (⌊a.lo * (den : ℚ)⌋ : ℚ) / (den : ℚ) ≤ a.lo
    exact (div_le_iff₀ hd').2 (Int.floor_le _)
  · change a.hi ≤ (⌈a.hi * (den : ℚ)⌉ : ℚ) / (den : ℚ)
    exact (le_div_iff₀ hd').2 (Int.le_ceil _)

theorem contains_roundBox {a : Box} {x : ℝ} (hx : Contains a x)
    {den : ℕ} (hd : 0 < den) : Contains (roundBox den a) x :=
  contains_widen hx (roundBox_widens a hd)

/-- A square-root enclosure for a varying radicand. Both endpoints of the
root interval must be nonnegative: squaring a negative upper endpoint would
otherwise give a false certificate. -/
def SqrtBoxChecked (rad root : Box) : Prop :=
  0 ≤ root.lo ∧ root.lo * root.lo ≤ rad.lo ∧
    rad.hi ≤ root.hi * root.hi ∧ 0 ≤ root.hi

instance (rad root : Box) : Decidable (SqrtBoxChecked rad root) :=
  inferInstanceAs (Decidable (0 ≤ root.lo ∧ root.lo * root.lo ≤ rad.lo ∧
    rad.hi ≤ root.hi * root.hi ∧ 0 ≤ root.hi))

theorem contains_sqrtBox {rad root : Box} {x : ℝ}
    (hx : Contains rad x) (h : SqrtBoxChecked rad root) :
    Contains root (Real.sqrt x) := by
  rcases h with ⟨hlo, hlow, hupp, hhi⟩
  have hlo' : (0 : ℝ) ≤ (root.lo : ℝ) := by exact_mod_cast hlo
  have hhi' : (0 : ℝ) ≤ (root.hi : ℝ) := by exact_mod_cast hhi
  have hlow' : (root.lo : ℝ) * (root.lo : ℝ) ≤ (rad.lo : ℝ) := by
    exact_mod_cast hlow
  have hupp' : (rad.hi : ℝ) ≤ (root.hi : ℝ) * (root.hi : ℝ) := by
    exact_mod_cast hupp
  have hlowx := hlow'.trans hx.1
  have huppx := hx.2.trans hupp'
  have hnonneg : (0 : ℝ) ≤ x :=
    (mul_self_nonneg (root.lo : ℝ)).trans hlowx
  constructor
  · exact (Real.le_sqrt hlo' hnonneg).2 (by simpa only [pow_two] using hlowx)
  · exact (Real.sqrt_le_left hhi').2 (by simpa only [pow_two] using huppx)

/-- A rationally decidable sufficient condition for enclosing a square root.
Both endpoints are required to be nonnegative, avoiding the extraneous branch
that would result from comparing only their squares. -/
def SqrtChecked (q : ℚ) (a : Box) : Prop :=
  0 ≤ a.lo ∧ a.lo * a.lo ≤ q ∧ q ≤ a.hi * a.hi ∧ 0 ≤ a.hi

instance (q : ℚ) (a : Box) : Decidable (SqrtChecked q a) :=
  inferInstanceAs (Decidable (0 ≤ a.lo ∧ a.lo * a.lo ≤ q ∧
    q ≤ a.hi * a.hi ∧ 0 ≤ a.hi))

theorem contains_sqrt {q : ℚ} {a : Box} (h : SqrtChecked q a) :
    Contains a (Real.sqrt (q : ℝ)) := by
  rcases h with ⟨hlo, hlow, hupp, hhi⟩
  have hlo' : (0 : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast hlo
  have hhi' : (0 : ℝ) ≤ (a.hi : ℝ) := by exact_mod_cast hhi
  have hlow' : (a.lo : ℝ) * (a.lo : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast hlow
  have hupp' : (q : ℝ) ≤ (a.hi : ℝ) * (a.hi : ℝ) := by
    exact_mod_cast hupp
  have hq : (0 : ℝ) ≤ (q : ℝ) :=
    (mul_self_nonneg (a.lo : ℝ)).trans hlow'
  constructor
  · exact (Real.le_sqrt hlo' hq).2 (by simpa only [pow_two] using hlow')
  · exact (Real.sqrt_le_left hhi').2 (by simpa only [pow_two] using hupp')

abbrev RPoint := ℝ × ℝ
abbrev QPoint := ℚ × ℚ
abbrev PointBox := Box × Box

def ContainsPoint (a : PointBox) (x : RPoint) : Prop :=
  Contains a.1 x.1 ∧ Contains a.2 x.2

def pointExact (p : QPoint) : PointBox := (singleton p.1, singleton p.2)

noncomputable def pointReal (p : QPoint) : RPoint := ((p.1 : ℝ), (p.2 : ℝ))

def pointAdd (a b : PointBox) : PointBox := (add a.1 b.1, add a.2 b.2)

def pointSub (a b : PointBox) : PointBox := (sub a.1 b.1, sub a.2 b.2)

def pointScale (r : Box) (a : PointBox) : PointBox := (mul r a.1, mul r a.2)

def pointClockwise (a : PointBox) : PointBox := (a.2, neg a.1)

/-- Signed doubled area, expressed directly in real coordinates. -/
noncomputable def orient (a b c : RPoint) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def orientBox (a b c : PointBox) : Box :=
  sub (mul (sub b.1 a.1) (sub c.2 a.2))
    (mul (sub b.2 a.2) (sub c.1 a.1))

theorem contains_pointExact (p : QPoint) :
    ContainsPoint (pointExact p) (pointReal p) :=
  ⟨contains_singleton p.1, contains_singleton p.2⟩

theorem contains_pointAdd {a b : PointBox} {x y : RPoint}
    (hx : ContainsPoint a x) (hy : ContainsPoint b y) :
    ContainsPoint (pointAdd a b) (x.1 + y.1, x.2 + y.2) :=
  ⟨contains_add hx.1 hy.1, contains_add hx.2 hy.2⟩

theorem contains_pointSub {a b : PointBox} {x y : RPoint}
    (hx : ContainsPoint a x) (hy : ContainsPoint b y) :
    ContainsPoint (pointSub a b) (x.1 - y.1, x.2 - y.2) :=
  ⟨contains_sub hx.1 hy.1, contains_sub hx.2 hy.2⟩

theorem contains_pointScale {a : PointBox} {r : Box} {x : RPoint} {t : ℝ}
    (ht : Contains r t) (hx : ContainsPoint a x) :
    ContainsPoint (pointScale r a) (t * x.1, t * x.2) :=
  ⟨contains_mul ht hx.1, contains_mul ht hx.2⟩

theorem contains_pointClockwise {a : PointBox} {x : RPoint}
    (hx : ContainsPoint a x) :
    ContainsPoint (pointClockwise a) (x.2, -x.1) :=
  ⟨hx.2, contains_neg hx.1⟩

theorem contains_orient {a b c : PointBox} {x y z : RPoint}
    (hx : ContainsPoint a x) (hy : ContainsPoint b y)
    (hz : ContainsPoint c z) :
    Contains (orientBox a b c) (orient x y z) :=
  contains_sub
    (contains_mul (contains_sub hy.1 hx.1) (contains_sub hz.2 hx.2))
    (contains_mul (contains_sub hy.2 hx.2) (contains_sub hz.1 hx.1))

theorem orient_pos_of_lo_pos {a b c : PointBox} {x y z : RPoint}
    (hx : ContainsPoint a x) (hy : ContainsPoint b y)
    (hz : ContainsPoint c z) (h : 0 < (orientBox a b c).lo) :
    0 < orient x y z := by
  have h' : (0 : ℝ) < ((orientBox a b c).lo : ℝ) := by exact_mod_cast h
  exact h'.trans_le (contains_orient hx hy hz).1

end Ununfoldability.Interval
