module

public import Ununfoldability.Vertex.Minima.QuadrilateralCoplanarity
public import Ununfoldability.Vertex.Minima.ResidualData

@[expose] public section

noncomputable section

/-!
# Actual four-hull residuals `003/4` and `006/2`

These are residual06 and residual20. Their four actual hull vertices on
the exceptional face, together with original boundary-edge simplicity,
give the quadrilateral coplanarity test. The actual other face hulls then
give the global four-vertex hull and the additional pair `(5,7)` on the
specified triangular-hull face. The proof does not assume a scalar sign,
plane relation, support direction, or cyclic support-graph completeness.

The geometric extra pair applies to every supported refinement assignment
whose stored completion uses it. Uncompiled draft.
-/

namespace Ununfoldability.Vertex.Minima.ResidualQuadrilateral

open Set
open ResidualData

def entry : Fin 2 → ResidualEntry := ![residual06, residual20]

def rotations : Fin 2 → VertexRotations := ![residual06_rotations, residual20_rotations]

def face (i : Fin 2) (f : Fin 7) : Fin (entry i).incidence.faces.length :=
  ⟨f.val, by
    have h : (entry i).incidence.faces.length = 7 := by fin_cases i <;> rfl
    simpa only [h] using f.isLt⟩

def source (i : Fin 2) := face i ((![3, 6] : Fin 2 → Fin 7) i)
def leftFace (i : Fin 2) := face i ((![4, 5] : Fin 2 → Fin 7) i)
def rightFace (i : Fin 2) := face i ((![5, 3] : Fin 2 → Fin 7) i)
def target (i : Fin 2) := face i ((![6, 4] : Fin 2 → Fin 7) i)
def a : Fin 2 → Nat := ![1, 0]
def b : Fin 2 → Nat := ![2, 3]
def c : Fin 2 → Nat := ![3, 2]
def x : Fin 2 → Nat := ![0, 1]
def left : Fin 2 → Nat := ![6, 1]
def right : Fin 2 → Nat := ![8, 6]

def hulls : Fin 2 → List (List Nat) :=
  ![[[0, 6, 7], [0, 7, 8], [2, 3, 4], [1, 2, 4, 5], [1, 2, 3], [3, 4, 5], [6, 8, 7]],
    [[1, 7, 8], [2, 3, 4], [6, 7, 8], [2, 4, 5], [1, 6, 7], [0, 3, 2], [0, 3, 4, 5]]]

def generators (i : Fin 2) (f : Fin (entry i).incidence.faces.length) : Finset Nat :=
  ((hulls i).getD f.val []).toFinset

def quadLabels (i : Fin 2) : Fin 4 → Nat := ![a i, b i, 4, 5]

def quadPoints {i : Fin 2} (geom : FaceGeometry (entry i).incidence) : Fin 4 → Plane :=
  fun j => geom.vertex (source i) (quadLabels i j)

theorem generator_labels (i : Fin 2) :
    ∀ f : Fin (entry i).incidence.faces.length, ∀ v ∈ generators i f,
      v ∈ (entry i).incidence.faces.getD f.val [] := by
  fin_cases i <;> decide +kernel

/-- The additional pair follows from the literal actual hull geometry in
both residuals. The four source points are required to be actual extreme
points of their hull, rather than merely conservative four-port choices. -/
theorem additional_pair (i : Fin 2)
    (geom : FaceGeometry (entry i).incidence)
    (hboundary : ∀ f : Fin (entry i).incidence.faces.length,
      SimplePolygonBoundary ((entry i).incidence.faces.getD f.val []) (geom.vertex f))
    (point : Nat → Space)
    (chart : Fin (entry i).incidence.faces.length → Plane →ᵃ[ℝ] Space)
    (hchart : ∀ f : Fin (entry i).incidence.faces.length,
      ∀ v ∈ (entry i).incidence.faces.getD f.val [], chart f (geom.vertex f v) = point v)
    (hinjective : Set.InjOn point (Finset.range (entry i).incidence.vertices : Set Nat))
    (hspan : affineSpan ℝ (point '' (Finset.range (entry i).incidence.vertices : Set Nat)) = ⊤)
    (hface : ∀ f : Fin (entry i).incidence.faces.length,
      geom.region f ⊆ convexHull ℝ (geom.vertex f '' (generators i f : Set Nat)))
    (hextreme : ∀ j : Fin 4, quadPoints geom j ∈
      (convexHull ℝ (Set.range (quadPoints geom))).extremePoints ℝ) :
    GeometricSupportPair geom (target i) 5 7 := by
  have hquadmem : ∀ j : Fin 4,
      quadLabels i j ∈ (entry i).incidence.faces.getD (source i).val [] := by
    fin_cases i <;> decide +kernel
  have hquadinjective : Function.Injective (quadPoints geom) := by
    have hlabelsinjective : Function.Injective (quadLabels i) := by
      fin_cases i <;> decide +kernel
    intro j k heq
    apply hlabelsinjective
    exact (hboundary (source i)).vertex_inj
      (List.mem_toFinset.mpr (hquadmem j)) (List.mem_toFinset.mpr (hquadmem k)) heq
  have hpoints : ∀ j : Fin 4,
      chart (source i) (quadPoints geom j) = point (quadLabels i j) := by
    intro j
    exact hchart (source i) (quadLabels i j) (hquadmem j)
  have hedges : Disjoint
      (segment ℝ (quadPoints geom 0) (quadPoints geom 1))
      (segment ℝ (quadPoints geom 2) (quadPoints geom 3)) := by
    apply simple_boundary_disjoint_segments (hboundary (source i))
    all_goals fin_cases i <;> decide +kernel
  have hglobal : ∀ v < (entry i).incidence.vertices,
      point v ∈ convexHull ℝ (point '' (({2, 3, 4, 7} : Finset Nat) : Set Nat)) := by
    apply global_hull_from_actual_face_hulls geom point chart hchart hinjective
      (by fin_cases i <;> decide +kernel) (generators i) (generator_labels i) hface
      {2, 3, 4, 7}
    fin_cases i <;> decide +kernel
  have hleft : point (x i) ∈ convexHull ℝ
      ({point (a i), point (b i), point (c i)} : Set Space) := by
    have hgen : generators i (leftFace i) = {a i, b i, c i} := by
      fin_cases i <;> decide +kernel
    simpa only [hgen, Finset.coe_insert, Finset.coe_singleton,
      Set.image_insert_eq, Set.image_singleton] using
      spatial_mem_of_face_hull geom (leftFace i) (generators i (leftFace i))
        (generator_labels i (leftFace i)) (hface (leftFace i)) point
        (chart (leftFace i)) (hchart (leftFace i))
        (show x i ∈ (entry i).incidence.faces.getD (leftFace i).val [] from
          by fin_cases i <;> decide +kernel)
  have hright : point (x i) ∈ convexHull ℝ ({point (c i), point 4, point 5} : Set Space) := by
    have hgen : generators i (rightFace i) = {c i, 4, 5} := by
      fin_cases i <;> decide +kernel
    simpa only [hgen, Finset.coe_insert, Finset.coe_singleton,
      Set.image_insert_eq, Set.image_singleton] using
      spatial_mem_of_face_hull geom (rightFace i) (generators i (rightFace i))
        (generator_labels i (rightFace i)) (hface (rightFace i)) point
        (chart (rightFace i)) (hchart (rightFace i))
        (show x i ∈ (entry i).incidence.faces.getD (rightFace i).val [] from
          by fin_cases i <;> decide +kernel)
  let reference : AffineSubspace ℝ Space :=
    affineSpan ℝ ({point (a i), point (b i), point (c i)} : Set Space)
  have ha : point (a i) ∈ reference := mem_affineSpan ℝ (by simp)
  have hb : point (b i) ∈ reference := mem_affineSpan ℝ (by simp)
  have hc : point (c i) ∈ reference := mem_affineSpan ℝ (by simp)
  have hd : point 4 ∈ reference := by
    have hxc : point (x i) ≠ point (c i) := by
      intro heq
      have hneq : x i ≠ c i := by fin_cases i <;> decide +kernel
      exact hneq (hinjective (by fin_cases i <;> decide +kernel)
        (by fin_cases i <;> decide +kernel) heq)
    have h := local_coplanarity_of_quadrilateral_hull (quadPoints geom) hquadinjective
      hextreme hedges (chart (source i)) (x := point (x i)) (c := point (c i))
      (by simpa [hpoints, quadLabels] using hleft)
      (by simpa [hpoints, quadLabels] using hright) hxc
    simpa [hpoints, quadLabels] using h
  have hy : point 5 ∈ reference := by
    have h := fourth_extreme_point_mem_affineSubspace (quadPoints geom) hquadinjective
      hextreme (chart (source i)) reference
      (by simpa [hpoints, quadLabels] using ha)
      (by simpa [hpoints, quadLabels] using hb)
      (by simpa [hpoints, quadLabels] using hd)
    simpa [hpoints, quadLabels] using h
  obtain ⟨height, hzero, hnonneg, hpos⟩ := exists_nonnegative_reference_height
    point hspan {2, 3, 4, 7} 7 hglobal reference ⟨point (a i), ha⟩
    (affineSpan_triangle_space_ne_top _ _ _)
    (by
      have hset : ({2, 3, 4, 7} : Finset Nat) = {b i, c i, 4, 7} := by
        fin_cases i <;> decide +kernel
      intro v hv hvseven
      rw [hset] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact hb
      · exact hc
      · exact hd
      · exact False.elim (hvseven rfl))
  have htarget : FaceTriangleHull geom (target i) (left i) (right i) 7 := by
    apply faceTriangleHull_of_containment geom (target i) (hboundary (target i))
      (left i) (right i) 7
    all_goals try (fin_cases i <;> decide +kernel)
    have hgen : generators i (target i) = {left i, right i, 7} := by
      fin_cases i <;> decide +kernel
    simpa only [hgen, Finset.coe_insert, Finset.coe_singleton,
      Set.image_insert_eq, Set.image_singleton] using hface (target i)
  exact htarget.support_of_spatial_height point (chart (target i)) (hchart (target i))
    (by fin_cases i <;> decide +kernel) height
    (hnonneg (left i) (by fin_cases i <;> decide +kernel))
    (hnonneg (right i) (by fin_cases i <;> decide +kernel)) hpos (hzero _ hy)

/-- The geometrically derived pair agrees with the literal stored extra
pair in each residual completion certificate. -/
theorem extra_supported (i : Fin 2)
    (geom : FaceGeometry (entry i).incidence)
    (hboundary : ∀ f : Fin (entry i).incidence.faces.length,
      SimplePolygonBoundary ((entry i).incidence.faces.getD f.val []) (geom.vertex f))
    (point : Nat → Space)
    (chart : Fin (entry i).incidence.faces.length → Plane →ᵃ[ℝ] Space)
    (hchart : ∀ f : Fin (entry i).incidence.faces.length,
      ∀ v ∈ (entry i).incidence.faces.getD f.val [], chart f (geom.vertex f v) = point v)
    (hinjective : Set.InjOn point (Finset.range (entry i).incidence.vertices : Set Nat))
    (hspan : affineSpan ℝ (point '' (Finset.range (entry i).incidence.vertices : Set Nat)) = ⊤)
    (hface : ∀ f : Fin (entry i).incidence.faces.length,
      geom.region f ⊆ convexHull ℝ (geom.vertex f '' (generators i f : Set Nat)))
    (hextreme : ∀ j : Fin 4, quadPoints geom j ∈
      (convexHull ℝ (Set.range (quadPoints geom))).extremePoints ℝ) :
    ∃ w ∈ (entry i).alternatives, ∃ hf : w.extra.face < (entry i).incidence.faces.length,
      GeometricSupportPair geom ⟨w.extra.face, hf⟩ w.extra.entry w.extra.exit := by
  have hp := additional_pair i geom hboundary point chart hchart hinjective hspan hface hextreme
  refine ⟨(entry i).alternatives.getD 0 default,
    by fin_cases i <;> decide +kernel, ?_, ?_⟩
  · fin_cases i <;> decide +kernel
  · fin_cases i <;> exact hp

end Ununfoldability.Vertex.Minima.ResidualQuadrilateral

end
