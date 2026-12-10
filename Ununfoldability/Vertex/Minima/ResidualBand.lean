module

public import Ununfoldability.Vertex.Minima.PentagonBand
public import Ununfoldability.Vertex.Minima.ExactResidualData

@[expose] public section

noncomputable section

/-!
# The literal three-pentagon residual rows

The finite checker records only boundary labels, model hulls, orientation,
and vertex coverage. Realized complete hulls then construct the actual
three-pentagon band, whose impossibility is already a geometric theorem.
No corner or plane-collapse conclusion is checked or assumed here.
Uncompiled draft; the finite proof expressions have not been evaluated.
-/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima

open Set

structure PentagonBandLabels where
  face : Fin 3 → Nat
  reverse : Fin 3 → Bool
  inner : Fin 3 → Nat
  outer : Fin 3 → Nat
  tip : Fin 3 → Nat

def PentagonBandLabels.cycle (w : PentagonBandLabels) (g : Incidence) (i : Fin 3) : List Nat :=
  if w.reverse i then (g.faces.getD (w.face i) []).reverse else g.faces.getD (w.face i) []

def PentagonBandLabels.Valid (w : PentagonBandLabels) (g : Incidence)
    (table : List (List Model)) (assignment : Assignment) : Prop :=
  (∀ i, w.face i < g.faces.length) ∧ Function.Injective w.face ∧
  (∀ i : Fin 3,
    [w.outer i, w.inner i, w.inner (bandNext i), w.outer (bandNext i), w.tip i].Nodup ∧
    CycleCorner (w.cycle g i) (w.outer i) (w.tip i) (w.inner i) ∧
    CycleCorner (w.cycle g i) (w.inner i) (w.outer i) (w.inner (bandNext i)) ∧
    CycleCorner (w.cycle g i) (w.inner (bandNext i)) (w.inner i) (w.outer (bandNext i)) ∧
    CycleCorner (w.cycle g i) (w.outer (bandNext i)) (w.inner (bandNext i)) (w.tip i) ∧
    w.tip i ∈ w.cycle g i ∧
    PentagonBoundaryEdges (w.cycle g i) (w.outer i) (w.inner i)
      (w.inner (bandNext i)) (w.outer (bandNext i)) (w.tip i) ∧
    CompleteHullModel (g.faces.getD (w.face i) []) (selectedModel table assignment (w.face i)) ∧
    (selectedModel table assignment (w.face i)).hull.toFinset =
      {w.outer i, w.outer (bandNext i), w.tip i}) ∧
  ∀ v : Fin g.vertices, ∃ i : Fin 3, v.val ∈ g.faces.getD (w.face i) []

instance (w : PentagonBandLabels) (g : Incidence) (table : List (List Model))
    (assignment : Assignment) : Decidable (w.Valid g table assignment) := by
  unfold PentagonBandLabels.Valid
  infer_instance

/-- Recover actual hull containment from the realized models; all the
remaining band data are the literal finite boundary facts. -/
def PentagonBandLabels.toBand (S : PolyhedralSurface)
    (table : List (List Model)) (a : Assignment)
    (hreal : ∀ f : Fin S.incidence.faces.length,
      FaceModelRealized S.geometry f (selectedModel table a f.val))
    (w : PentagonBandLabels) (hw : w.Valid S.incidence table a) :
    TriangularPentagonBand S := by
  refine {
    face := fun i => ⟨w.face i, hw.1 i⟩
    face_injective := ?_
    reverse := w.reverse
    inner := w.inner
    outer := w.outer
    tip := w.tip
    pentagon := ?_
    covers := ?_ }
  · intro i j heq
    exact hw.2.1 (congrArg Fin.val heq)
  · intro i
    let f : Fin S.incidence.faces.length := ⟨w.face i, hw.1 i⟩
    let P := orientedFacePolygon S f (w.reverse i)
    obtain ⟨hnodup, hca, hcx, hcy, hcb, hcmem, hedges, hcomplete, hhull⟩ := hw.2.2.1 i
    refine ⟨hnodup, hca, hcx, hcy, hcb, hcmem,
      pentagonFrontier_of_boundaryEdges P _ _ _ _ _ hedges, ?_⟩
    have hface : S.geometry.region f ⊆ convexHull ℝ (faceVertices S.geometry f : Set Plane) := by
      apply (S.face_hull_containment f).trans
      apply convexHull_mono
      rintro p ⟨v, hv, rfl⟩
      exact (mem_faceVertices S.geometry f _).mpr ⟨v, List.mem_toFinset.mp hv, rfl⟩
    have hcontain := (hreal f).region_subset_hull hcomplete hface
    change (S.polygon f).region ⊆ convexHull ℝ
      ((S.polygon f).vertex '' ((selectedModel table a (w.face i)).hull.toFinset : Set Nat)) at hcontain
    simpa only [P, orientedFacePolygon_region, orientedFacePolygon_vertex, hhull,
      Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton] using hcontain
  · intro v hv
    exact hw.2.2.2 ⟨v, hv⟩

namespace ResidualBand

open ExactResidualData

/-- The two cap subdivisions have the same oriented band. The final
variant uses the separately labeled inner triangle `4,3,2`. -/
def labels (i : Fin 29) : PentagonBandLabels :=
  if i.val = 24 then {
    face := ![5, 6, 7]
    reverse := ![false, true, false]
    inner := ![4, 3, 2]
    outer := ![5, 8, 1]
    tip := ![0, 7, 6] }
  else {
    face := if i.val = 23 then ![5, 7, 6] else ![4, 6, 5]
    reverse := ![true, false, false]
    inner := ![0, 8, 7]
    outer := ![4, 3, 6]
    tip := ![2, 1, 5] }

/-- All actual notch inputs in the 140 old refinement rows have exactly
the finite hull and boundary data needed by the geometric band theorem. -/
theorem labels_valid (i : Fin 29) (a : Assignment)
    (ha : a ∈ assignmentsFor (table i))
    (hnotch : NotchInput (entry i).incidence (table i) a (entry i).notch) :
    (labels i).Valid (entry i).incidence (table i) a := by
  have hall : ∀ i : Fin 29, ∀ a ∈ assignmentsFor (table i),
      NotchInput (entry i).incidence (table i) a (entry i).notch →
        (labels i).Valid (entry i).incidence (table i) a := by
    intro i
    fin_cases i <;> decide +kernel
  exact hall i a ha hnotch

/-- The complete notch branch of the literal residual certificate is
impossible for an actual embedded polyhedral surface. -/
theorem impossible (i : Fin 29) (S : PolyhedralSurface)
    (hinc : S.incidence = (entry i).incidence) (a : Assignment)
    (ha : a ∈ assignmentsFor (table i))
    (hreal : ∀ f : Fin S.incidence.faces.length,
      FaceModelRealized S.geometry f (selectedModel (table i) a f.val))
    (hnotch : NotchInput (entry i).incidence (table i) a (entry i).notch) : False := by
  have hw : (labels i).Valid S.incidence (table i) a := by
    rw [hinc]
    exact labels_valid i a ha hnotch
  exact triangularPentagonBand_impossible S
    (PentagonBandLabels.toBand S (table i) a hreal (labels i) hw)

end ResidualBand

end Ununfoldability.Vertex.Minima

end
