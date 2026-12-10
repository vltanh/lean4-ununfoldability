module

public import Ununfoldability.Vertex.NotchGeometry
public import Ununfoldability.Vertex.Minima.ResidualData

@[expose] public section

noncomputable section

namespace Ununfoldability.Vertex.Minima

open Set
open scoped BigOperators

/-- The support-strip geometry of actual intact polygon regions. -/
def geometryOfPolygons {g : Incidence}
    (polygon : (f : Fin g.faces.length) → PolygonRegion (g.faces.getD f.val [])) :
    FaceGeometry g where
  region f := (polygon f).region
  vertex f := (polygon f).vertex
  vertex_mem f v hv := (polygon f).vertex_mem v hv
  interior_nonempty f := (polygon f).interior_nonempty

theorem mem_triangle_of_combination
    {E : Type*} [AddCommGroup E] [Module ℝ E] {a b c x : E}
    {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hsum : α + β + γ = 1) (hx : x = α • a + β • b + γ • c) :
    x ∈ convexHull ℝ ({a, b, c} : Set E) := by
  apply mem_convexHull_of_exists_fintype (![α, β, γ] : Fin 3 → ℝ)
    (![a, b, c] : Fin 3 → E)
  · intro i
    fin_cases i <;> assumption
  · simpa [Fin.sum_univ_succ, add_assoc] using hsum
  · intro i
    fin_cases i <;> simp
  · simpa [Fin.sum_univ_succ, add_assoc] using hx.symm

/-- The literal residual check and its literal rotation check together
retain the local noncrossing property of every additional-pair trail. -/
theorem residual_alternatives_noncrossing
    (e : ResidualEntry) (rotations : VertexRotations) (a : Assignment)
    (hvalid : HasAlternativeTrails e.incidence (refinementTable e.incidence e.original)
      a e.alternatives)
    (hcheck : checkNoncrossingWitnesses e.incidence rotations
      ⟨e.trails ++ e.alternatives.map Alternative.trail⟩ = true) :
    HasAlternativeTrailsWith
      (fun t => IsRotationSystem e.incidence rotations ∧ NoninterlacingTrail rotations t)
      e.incidence (refinementTable e.incidence e.original) a e.alternatives := by
  have hr := (checkNoncrossingWitnesses_iff e.incidence rotations
    ⟨e.trails ++ e.alternatives.map Alternative.trail⟩).mp hcheck
  refine ⟨hvalid.1, ?_⟩
  intro w hw
  refine ⟨hvalid.2 w hw, hr.1, ?_⟩
  have hmem : w.trail ∈ e.trails ++ e.alternatives.map Alternative.trail :=
    List.mem_append_right _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
  have hib : i < (⟨e.trails ++ e.alternatives.map Alternative.trail⟩ : Array Trail).size := hi
  have ht := hr.2 i (List.mem_range.mpr hib)
  rw [← Array.getElem_eq_getD (h := hib) []] at ht
  change NoninterlacingTrail rotations
    ((e.trails ++ e.alternatives.map Alternative.trail)[i]) at ht
  simpa only [heq] using ht

end Ununfoldability.Vertex.Minima

end
