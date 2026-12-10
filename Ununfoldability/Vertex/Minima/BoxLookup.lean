module

public import Mathlib.Data.List.Basic

@[expose] public section

/-!
# Kernel-friendly certificate lookup

The exporter may supply any binary search tree. Its ordering and balance are
not trusted: an independent linear agreement check compares every lookup
with the original array. The decision replay then uses the checked lookup
without repeatedly traversing a large array literal in the kernel.
-/

namespace Ununfoldability.Vertex.Minima

inductive LookupTree (α : Type*) where
  | empty
  | node (key : Nat) (value : α) (left right : LookupTree α)
  deriving DecidableEq, Inhabited, Repr

namespace LookupTree

def lookup {α : Type*} : LookupTree α → Nat → α → α
  | .empty, _, fallback => fallback
  | .node key value left right, j, fallback =>
      if j = key then value
      else if j < key then lookup left j fallback else lookup right j fallback

/-- Compare in list order, so checking the agreement itself does not perform
a quadratic sequence of array lookups. -/
def checkList {α : Type*} [DecidableEq α] (tree : LookupTree α) (fallback : α) :
    Nat → List α → Bool
  | _, [] => true
  | start, value :: rest =>
      decide (tree.lookup start fallback = value) && checkList tree fallback (start + 1) rest

theorem checkList_sound {α : Type*} [DecidableEq α]
    (tree : LookupTree α) (fallback : α) (values : List α) (start : Nat)
    (h : checkList tree fallback start values = true)
    (j : Nat) (hj : j < values.length) :
    tree.lookup (start + j) fallback = values.getD j fallback := by
  induction values generalizing start j with
  | nil => simp at hj
  | cons value rest ih =>
    have hh := Bool.and_eq_true_iff.mp h
    cases j with
    | zero => simpa using of_decide_eq_true hh.1
    | succ j =>
      have hr := ih (start + 1) hh.2 j (by simpa using hj)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr

/-- The requested index range is also checked, rather than inferred from
an externally supplied certificate size. -/
def checkAgreement {α : Type*} [DecidableEq α]
    (tree : LookupTree α) (values : Array α) (n : Nat) (fallback : α) : Bool :=
  decide (n ≤ values.size) && checkList tree fallback 0 values.toList

theorem checkAgreement_sound {α : Type*} [DecidableEq α]
    (tree : LookupTree α) (values : Array α) (n : Nat) (fallback : α)
    (h : checkAgreement tree values n fallback = true)
    (j : Nat) (hj : j < n) :
    tree.lookup j fallback = values.getD j fallback := by
  have hh := Bool.and_eq_true_iff.mp h
  have hn : n ≤ values.size := of_decide_eq_true hh.1
  have hb : j < values.toList.length := by simpa using Nat.lt_of_lt_of_le hj hn
  simpa [Array.getD_eq_getD_getElem?] using
    checkList_sound tree fallback values.toList 0 hh.2 j hb

end LookupTree

end Ununfoldability.Vertex.Minima
