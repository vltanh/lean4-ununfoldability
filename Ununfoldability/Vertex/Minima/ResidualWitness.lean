module

public import Ununfoldability.Vertex.Minima.ResidualCertificate
public import Ununfoldability.Vertex.Noncrossing

@[expose] public section

/-!
# Properties of the actual residual completion witnesses

The residual checker returns a concrete stored trail, or checks every stored
additional-pair completion. This refinement retains an independently verified
property of those exact witnesses. In particular, local noncrossing checks can
be carried through the finite disjunction without asserting that an arbitrary
support trail has the same property.

The geometric availability of an additional support pair, and the geometric
impossibility of the other residual predicates, remain separate obligations.
-/

namespace Ununfoldability.Vertex.Minima

/-- Every stored additional-pair completion has both the checked support
semantics and the independently established witness property. -/
def HasAlternativeTrailsWith (P : Trail → Prop) (g : Incidence)
    (table : List (List Model)) (a : Assignment) (ws : List Alternative) : Prop :=
  ws ≠ [] ∧ ∀ w ∈ ws, AlternativeValid g table a w ∧ P w.trail

/-- The exact residual disjunction, retaining a property of each trail
actually selected by the checker. -/
def ResidualCoveredWith (P : Trail → Prop) (e : ResidualEntry)
    (a : Assignment) : Prop :=
  let table := refinementTable e.incidence e.original
  (∃ t, IsSupportTrail e.incidence table a t ∧ P t) ∨
    HullExcluded e.incidence table a ∨ SharedCornerInput e.incidence table a ∨
    NotchInput e.incidence table a e.notch ∨
    HasAlternativeTrailsWith P e.incidence table a e.alternatives

/-- Carry a property of all supplied direct and alternative completion
trails through every accepted residual row. The property need not be
decidable; concrete callers obtain it from a separate finite checker. -/
theorem checkResidualEntry_sound_with (e : ResidualEntry)
    (h : checkResidualEntry e = true) (P : Trail → Prop)
    (htrails : ∀ t ∈ e.trails, P t)
    (halternatives : ∀ w ∈ e.alternatives, P w.trail)
    (a : Assignment)
    (ha : a ∈ assignmentsFor (refinementTable e.incidence e.original)) :
    ResidualCoveredWith P e a := by
  obtain ⟨code, _, hc⟩ := checkResidualRows_sound e
    (refinementTable e.incidence e.original)
    (assignmentsFor (refinementTable e.incidence e.original)) e.outcomes
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2 a ha
  cases code with
  | zero => exact Or.inr (Or.inl hc)
  | succ code =>
    cases code with
    | zero => exact Or.inr (Or.inr (Or.inl hc))
    | succ code =>
      cases code with
      | zero => exact Or.inr (Or.inr (Or.inr (Or.inl hc)))
      | succ code =>
        cases code with
        | zero =>
          apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr
          exact ⟨hc.1, fun w hw => ⟨hc.2 w hw, halternatives w hw⟩⟩
        | succ j =>
          refine Or.inl ⟨e.trails.getD j [], hc.2, htrails _ ?_⟩
          simp [List.getD_eq_getElem?_getD, hc.1]

/-- An exporter may combine the two witness families into one list for a
single finite property check. This theorem splits that verified list without
discarding either family. -/
theorem checkResidualEntry_sound_with_all (e : ResidualEntry)
    (h : checkResidualEntry e = true) (P : Trail → Prop)
    (hw : ∀ t ∈ e.trails ++ e.alternatives.map Alternative.trail, P t)
    (a : Assignment)
    (ha : a ∈ assignmentsFor (refinementTable e.incidence e.original)) :
    ResidualCoveredWith P e a := by
  apply checkResidualEntry_sound_with e h P
  · intro t ht
    exact hw t (List.mem_append_left _ ht)
  · intro w hwmem
    exact hw w.trail (List.mem_append_right _ (List.mem_map.mpr ⟨w, hwmem, rfl⟩))
  · exact ha

/-- Every resulting direct or additional-pair completion trail has valid
original vertex rotations and noninterlacing transitions at every vertex. -/
def NoncrossingResidualCovered (e : ResidualEntry) (rotations : VertexRotations)
    (a : Assignment) : Prop :=
  ResidualCoveredWith
    (fun t => IsRotationSystem e.incidence rotations ∧ NoninterlacingTrail rotations t) e a

/-- The actual stored noncrossing witnesses strengthen the whole residual
coverage theorem, including every additional-pair alternative. No general
Euler-switching theorem is assumed. -/
theorem checkResidualEntry_noncrossing_sound (e : ResidualEntry)
    (rotations : VertexRotations) (h : checkResidualEntry e = true)
    (hnc : checkNoncrossingWitnesses e.incidence rotations
      ⟨e.trails ++ e.alternatives.map Alternative.trail⟩ = true)
    (a : Assignment)
    (ha : a ∈ assignmentsFor (refinementTable e.incidence e.original)) :
    NoncrossingResidualCovered e rotations a := by
  have hr := (checkNoncrossingWitnesses_iff e.incidence rotations
    ⟨e.trails ++ e.alternatives.map Alternative.trail⟩).mp hnc
  apply checkResidualEntry_sound_with_all e h
    (fun t => IsRotationSystem e.incidence rotations ∧ NoninterlacingTrail rotations t)
    ?_ a ha
  intro t ht
  refine ⟨hr.1, ?_⟩
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem ht
  have hib : i < (⟨e.trails ++ e.alternatives.map Alternative.trail⟩ : Array Trail).size := hi
  have hw := hr.2 i (List.mem_range.mpr hib)
  rw [← Array.getElem_eq_getD (h := hib) []] at hw
  change NoninterlacingTrail rotations
    ((e.trails ++ e.alternatives.map Alternative.trail)[i]) at hw
  simpa only [heq] using hw

end Ununfoldability.Vertex.Minima
