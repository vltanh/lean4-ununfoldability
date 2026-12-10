module

public import Ununfoldability.Vertex.Minima.Certificate

@[expose] public section

/-!
# Exhaustive domains for compressed certificate replay

A domain gives a list of possible model indices at every face. Binary
branching into a selected value and its erasure covers every original
assignment. Empty domains have no assignments; singleton domains have
exactly one. These facts justify decision-tree compression without trusting
the program that discovered the tree.
-/

namespace Ununfoldability.Vertex.Minima

def Fits (a : Assignment) (domain : Box) : Prop :=
  a.length = domain.length ∧
    ∀ i ∈ List.range domain.length, a.getD i 0 ∈ domain.getD i []

theorem fits_cons_iff (j : Nat) (a : Assignment) (xs : List Nat) (domain : Box) :
    Fits (j :: a) (xs :: domain) ↔ j ∈ xs ∧ Fits a domain := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa using h.2 0 (by simp)
    · simpa using h.1
    · intro i hi
      have hbound : i + 1 ∈ List.range (xs :: domain).length := by
        simp only [List.mem_range, List.length_cons] at hi ⊢
        omega
      simpa using h.2 (i + 1) hbound
  · rintro ⟨hj, h⟩
    refine ⟨by simpa using h.1, ?_⟩
    intro i hi
    cases i with
    | zero => simpa using hj
    | succ i =>
      have hbound : i ∈ List.range domain.length := by
        simp only [List.mem_range, List.length_cons] at hi ⊢
        omega
      simpa using h.2 i hbound

theorem fits_modelDomain {table : List (List Model)} {a : Assignment}
    (ha : AdmissibleAssignment table a) :
    Fits a (table.map (fun ms => List.range ms.length)) := by
  induction table generalizing a with
  | nil =>
    cases a with
    | nil => simp [Fits]
    | cons _ _ => simp [AdmissibleAssignment] at ha
  | cons ms table ih =>
    cases a with
    | nil => simp [AdmissibleAssignment] at ha
    | cons j a =>
      exact (fits_cons_iff _ _ _ _).mpr
        ⟨List.mem_range.mpr ha.1, ih ha.2⟩

private theorem getD_at {α : Type*} (xs : List α) (i : Nat) (d : α)
    (hi : i < xs.length) : xs.getD i d = xs[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem fits_no_empty {a : Assignment} {domain : Box} (ha : Fits a domain) :
    [] ∉ domain := by
  intro he
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem he
  have hm := ha.2 i (List.mem_range.mpr hi)
  rw [getD_at domain i [] hi, heq] at hm
  exact List.not_mem_nil hm

private theorem singleton_getD_of_mem {xs : List Nat} {x : Nat}
    (hx : x ∈ xs) (hlen : xs.length = 1) : x = xs.getD 0 0 := by
  cases xs with
  | nil => simp at hx
  | cons y ys =>
    cases ys with
    | nil => simpa using hx
    | cons _ _ => simp at hlen

theorem fits_unique_of_singletons {a : Assignment} {domain : Box}
    (ha : Fits a domain) (hone : ∀ xs ∈ domain, xs.length = 1) :
    a = domain.map (fun xs => xs.getD 0 0) := by
  apply List.ext_getElem (by simpa using ha.1)
  intro i hi hj
  have hid : i < domain.length := by simpa using hj
  have hm := ha.2 i (List.mem_range.mpr hid)
  have hlen : (domain.getD i []).length = 1 := by
    rw [getD_at domain i [] hid]
    exact hone _ (List.getElem_mem hid)
  have hvalue := singleton_getD_of_mem hm hlen
  simpa only [getD_at a i 0 hi, getD_at domain i [] hid,
    List.getElem_map] using hvalue

private theorem domain_getD_set (domain : Box) (f i : Nat) (xs : List Nat)
    (hi : i < domain.length) :
    (domain.set f xs).getD i [] =
      if f = i then xs else domain.getD i [] := by
  rw [getD_at (domain.set f xs) i [] (by simpa using hi),
    List.getElem_set, getD_at domain i [] hi]

theorem fits_set_singleton {a : Assignment} {domain : Box}
    (ha : Fits a domain) (f j : Nat) (heq : a.getD f 0 = j) :
    Fits a (domain.set f [j]) := by
  refine ⟨by simpa using ha.1, ?_⟩
  intro i hi
  have hid : i < domain.length := by simpa using List.mem_range.mp hi
  rw [domain_getD_set domain f i [j] hid]
  by_cases hfi : f = i
  · subst i
    rw [ite_eq_left rfl]
    exact List.mem_singleton.mpr heq
  · simp only [hfi, ↓reduceIte]
    exact ha.2 i (List.mem_range.mpr hid)

theorem fits_set_erase {a : Assignment} {domain : Box}
    (ha : Fits a domain) (f j : Nat) (hne : a.getD f 0 ≠ j) :
    Fits a (domain.set f ((domain.getD f []).erase j)) := by
  refine ⟨by simpa using ha.1, ?_⟩
  intro i hi
  have hid : i < domain.length := by simpa using List.mem_range.mp hi
  rw [domain_getD_set domain f i ((domain.getD f []).erase j) hid]
  by_cases hfi : f = i
  · subst i
    simp only [↓reduceIte]
    exact (List.mem_erase_of_ne hne).mpr (ha.2 f (List.mem_range.mpr hid))
  · simp only [hfi, ↓reduceIte]
    exact ha.2 i (List.mem_range.mpr hid)

/-- Every assignment goes into at least one of the two explicitly checked
branches. No fresh model or unverified list partition is used. -/
theorem fits_split {a : Assignment} {domain : Box} (ha : Fits a domain)
    (f j : Nat) :
    Fits a (domain.set f [j]) ∨
      Fits a (domain.set f ((domain.getD f []).erase j)) := by
  by_cases h : a.getD f 0 = j
  · exact Or.inl (fits_set_singleton ha f j h)
  · exact Or.inr (fits_set_erase ha f j h)

/-- Retain all model values satisfying a Boolean predicate at one face. -/
theorem fits_set_filter {a : Assignment} {domain : Box} (ha : Fits a domain)
    (f : Nat) (p : Nat → Bool) (hp : p (a.getD f 0) = true) :
    Fits a (domain.set f ((domain.getD f []).filter p)) := by
  refine ⟨by simpa using ha.1, ?_⟩
  intro i hi
  have hid : i < domain.length := by simpa using List.mem_range.mp hi
  rw [domain_getD_set domain f i ((domain.getD f []).filter p) hid]
  by_cases hfi : f = i
  · subst i
    rw [ite_eq_left rfl]
    exact List.mem_filter.mpr ⟨ha.2 f (List.mem_range.mpr hid), hp⟩
  · simp only [hfi, ↓reduceIte]
    exact ha.2 i (List.mem_range.mpr hid)

/-- Subset/complement branching is exhaustive even when the selected subset
has more than one value. This permits stronger certificate compression. -/
theorem fits_set_filter_split {a : Assignment} {domain : Box}
    (ha : Fits a domain) (f : Nat) (p : Nat → Bool) :
    Fits a (domain.set f ((domain.getD f []).filter p)) ∨
      Fits a (domain.set f ((domain.getD f []).filter (fun j => !p j))) := by
  by_cases hp : p (a.getD f 0) = true
  · exact Or.inl (fits_set_filter ha f p hp)
  · apply Or.inr
    apply fits_set_filter ha f (fun j => !p j)
    cases hval : p (a.getD f 0) with
    | false => rfl
    | true => exact (hp hval).elim

theorem fits_subset {a : Assignment} {domain box : Box} {g : Incidence}
    (ha : Fits a domain) (hlen : domain.length = g.faces.length)
    (hsub : ∀ f ∈ List.range domain.length,
      ∀ j ∈ domain.getD f [], j ∈ box.getD f []) :
    InBox g a box := by
  intro f hf
  have hfd : f ∈ List.range domain.length := by simpa only [hlen] using hf
  exact hsub f hfd _ (ha.2 f hfd)

end Ununfoldability.Vertex.Minima
