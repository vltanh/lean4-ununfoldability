module

public import Ununfoldability.Vertex.PolyhedralSurface
public import Ununfoldability.Vertex.SevenFaceRigidObstruction
public import Mathlib.LinearAlgebra.AffineSpace.Combination
public import Mathlib.Tactic.IntervalCases

@[expose] public section

noncomputable section

/-!
# Exact data and the color cut for the seven-face surface

The labels are `P = 0`, `X = 1,2,3`, `Y = 4,5,6`, and `Z = 7,8,9`.
The first three faces are the light kites. The next three are the dark
pentagons, and the last is the dark base triangle. Spatial points use one
common factor `sqrt 2` times the integer-coordinate construction so that
the planar regions already used in the obstruction have isometric charts.

The finite incidence, metric charts, original-vertex agreement, and color
cut are proved from these data. The spherical-carrier and exact spatial
cell-intersection assertions are separate geometric obligations; this
module does not hide them in an assumed `PolyhedralSurface` constructor.
Uncompiled draft.
-/

namespace Ununfoldability.Vertex.SevenFace

open Set Minima
open scoped BigOperators

def surfaceIncidence : Incidence where
  vertices := 10
  faces := [
    [0, 2, 4, 3], [0, 3, 5, 1], [0, 1, 6, 2],
    [8, 9, 6, 1, 5], [9, 7, 4, 2, 6], [7, 8, 5, 3, 4],
    [7, 8, 9]]
  edges := [(0, 1), (0, 2), (0, 3), (1, 5), (1, 6), (2, 4), (2, 6),
    (3, 4), (3, 5), (4, 7), (5, 8), (6, 9), (7, 8), (7, 9), (8, 9)]

theorem surfaceIncidence_wellFormed : surfaceIncidence.WellFormed := by decide

theorem surfaceIncidence_counts : surfaceIncidence.vertices = 10 ∧
    surfaceIncidence.edges.length = 15 ∧ surfaceIncidence.faces.length = 7 := by
  decide

def surfaceRotations : VertexRotations := [
  [0, 1, 2], [1, 2, 3], [0, 2, 4], [0, 1, 5], [0, 4, 5],
  [1, 3, 5], [2, 3, 4], [4, 5, 6], [3, 5, 6], [3, 4, 6]]

theorem surfaceRotations_valid : IsRotationSystem surfaceIncidence surfaceRotations :=
  (checkRotationSystem_iff surfaceIncidence surfaceRotations).mp (by decide)

def faceCycle (f : Fin 7) : List Nat := surfaceIncidence.faces.getD f.val []

def rootTwo : ℝ := Real.sqrt 2
def rootThree : ℝ := Real.sqrt 3

theorem rootTwo_pos : 0 < rootTwo := by
  exact Real.sqrt_pos.mpr (by norm_num)

theorem rootTwo_sq : rootTwo ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem rootThree_pos : 0 < rootThree := by
  exact Real.sqrt_pos.mpr (by norm_num)

theorem rootThree_sq : rootThree ^ 2 = 3 := Real.sq_sqrt (by norm_num)

def rawPoint : Nat → Space
  | 0 => ![10, 10, 10]
  | 1 => ![0, -5, -5]
  | 2 => ![-5, 0, -5]
  | 3 => ![-5, -5, 0]
  | 4 => ![-2, 0, 0]
  | 5 => ![0, -2, 0]
  | 6 => ![0, 0, -2]
  | 7 => ![-11, 0, 0]
  | 8 => ![0, -11, 0]
  | 9 => ![0, 0, -11]
  | _ => 0

def surfacePoint (v : Nat) : Space := fun i => rootTwo * rawPoint v i

theorem rawPoint_injective : Set.InjOn rawPoint (Finset.range 10 : Set Nat) := by
  intro u hu v hv huv
  have hu' : u < 10 := Finset.mem_range.mp hu
  have hv' : v < 10 := Finset.mem_range.mp hv
  interval_cases u <;> interval_cases v <;>
    norm_num [rawPoint, funext_iff, Fin.forall_fin_succ] at huv ⊢

theorem surfacePoint_injective :
    Set.InjOn surfacePoint (Finset.range 10 : Set Nat) := by
  intro u hu v hv huv
  apply rawPoint_injective hu hv
  funext i
  have hi := congrFun huv i
  change rootTwo * rawPoint u i = rootTwo * rawPoint v i at hi
  exact (mul_left_cancel₀ (ne_of_gt rootTwo_pos)) hi

/-- Four literal original vertices span the full ambient affine space;
the coefficients are given explicitly for every spatial point. -/
theorem surfacePoint_full_span :
    affineSpan ℝ (surfacePoint '' (Finset.range 10 : Set Nat)) = ⊤ := by
  classical
  let corners : Fin 4 → Space :=
    ![surfacePoint 0, surfacePoint 7, surfacePoint 8, surfacePoint 9]
  have hsubset : Set.range corners ⊆ surfacePoint '' (Finset.range 10 : Set Nat) := by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨0, by norm_num, rfl⟩
    · exact ⟨7, by norm_num, rfl⟩
    · exact ⟨8, by norm_num, rfl⟩
    · exact ⟨9, by norm_num, rfl⟩
  apply top_unique
  intro x _
  let t : ℝ := (x 0 + x 1 + x 2 + 11 * rootTwo) / (41 * rootTwo)
  let weight : Fin 4 → ℝ := ![t,
    (10 * rootTwo * t - x 0) / (11 * rootTwo),
    (10 * rootTwo * t - x 1) / (11 * rootTwo),
    (10 * rootTwo * t - x 2) / (11 * rootTwo)]
  have hsum : ∑ i : Fin 4, weight i = 1 := by
    simp [weight, t, Fin.sum_univ_succ]
    field_simp [ne_of_gt rootTwo_pos]
    ring
  have hlinear : (∑ i : Fin 4, weight i • corners i) = x := by
    funext j
    fin_cases j <;>
      simp [weight, t, corners, surfacePoint, rawPoint, Fin.sum_univ_succ] <;>
        field_simp [ne_of_gt rootTwo_pos] <;> ring
  have hmem := affineCombination_mem_affineSpan hsum corners
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum, hlinear] at hmem
  exact (affineSpan_mono ℝ hsubset) hmem

/-- Original corner coordinates in the canonical planar regions. -/
def faceVertex (f : Fin 7) (v : Nat) : Plane :=
  match f.val, v with
  | 0, 0 => kiteA | 0, 2 => kiteL | 0, 4 => 0 | 0, 3 => kiteR
  | 1, 0 => kiteA | 1, 3 => kiteL | 1, 5 => 0 | 1, 1 => kiteR
  | 2, 0 => kiteA | 2, 1 => kiteL | 2, 6 => 0 | 2, 2 => kiteR
  | 3, 8 => (-13, -9) | 3, 9 => pentagonZ | 3, 6 => 0
  | 3, 1 => pentagonX | 3, 5 => pentagonW
  | 4, 9 => (-13, -9) | 4, 7 => pentagonZ | 4, 4 => 0
  | 4, 2 => pentagonX | 4, 6 => pentagonW
  | 5, 7 => (-13, -9) | 5, 8 => pentagonZ | 5, 5 => 0
  | 5, 3 => pentagonX | 5, 4 => pentagonW
  | 6, 7 => (0, 0) | 6, 8 => (22, 0) | 6, 9 => (11, 11 * rootThree)
  | _, _ => 0

def baseRegion : Set Plane :=
  convexHull ℝ {(0, 0), (22, 0), (11, 11 * rootThree)}

def planarRegion (f : Fin 7) : Set Plane :=
  if f.val < 3 then kiteRegion else if f.val < 6 then pentagonRegion else baseRegion

def chartOrigin : Fin 7 → Space := ![
  ![-2 * rootTwo, 0, 0], ![0, -2 * rootTwo, 0], ![0, 0, -2 * rootTwo],
  ![0, 0, -2 * rootTwo], ![-2 * rootTwo, 0, 0], ![0, -2 * rootTwo, 0],
  ![-11 * rootTwo, 0, 0]]

def chartU : Fin 7 → Space := ![
  ![0, -rootTwo / 2, rootTwo / 2],
  ![rootTwo / 2, 0, -rootTwo / 2],
  ![-rootTwo / 2, rootTwo / 2, 0],
  ![0, rootTwo / 2, -rootTwo / 2],
  ![-rootTwo / 2, 0, rootTwo / 2],
  ![rootTwo / 2, -rootTwo / 2, 0],
  ![rootTwo / 2, -rootTwo / 2, 0]]

def chartV : Fin 7 → Space := ![
  ![6 * rootTwo / (2 * kiteHeight), 5 * rootTwo / (2 * kiteHeight),
    5 * rootTwo / (2 * kiteHeight)],
  ![5 * rootTwo / (2 * kiteHeight), 6 * rootTwo / (2 * kiteHeight),
    5 * rootTwo / (2 * kiteHeight)],
  ![5 * rootTwo / (2 * kiteHeight), 5 * rootTwo / (2 * kiteHeight),
    6 * rootTwo / (2 * kiteHeight)],
  ![0, rootTwo / 2, rootTwo / 2],
  ![rootTwo / 2, 0, rootTwo / 2],
  ![rootTwo / 2, rootTwo / 2, 0],
  ![rootTwo / (2 * rootThree), rootTwo / (2 * rootThree), -rootTwo / rootThree]]

def spatialFrameChart (o u v : Space) : Plane →ᵃ[ℝ] Space where
  toFun p := fun i => o i + u i * p.1 + v i * p.2
  linear := {
    toFun p := fun i => u i * p.1 + v i * p.2
    map_add' := by intro p q; funext i; dsimp; ring
    map_smul' := by intro r p; funext i; dsimp; ring }
  map_vadd' := by intro p q; funext i; dsimp; ring

def spaceDot (u v : Space) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

theorem spatialFrameChart_isometric (o u v : Space)
    (hu : spaceDot u u = 1) (hv : spaceDot v v = 1) (huv : spaceDot u v = 0)
    (p q : Plane) :
    spatialEuclideanSq (spatialFrameChart o u v p) (spatialFrameChart o u v q) =
      euclideanSq p q := by
  calc
    spatialEuclideanSq (spatialFrameChart o u v p) (spatialFrameChart o u v q) =
        (q.1 - p.1) ^ 2 * spaceDot u u +
          2 * (q.1 - p.1) * (q.2 - p.2) * spaceDot u v +
          (q.2 - p.2) ^ 2 * spaceDot v v := by
      simp [spatialEuclideanSq, Fin.sum_univ_succ, spatialFrameChart, spaceDot] <;> ring
    _ = euclideanSq p q := by rw [hu, hv, huv]; dsimp [euclideanSq]; ring

def surfaceChart (f : Fin 7) : Plane →ᵃ[ℝ] Space :=
  spatialFrameChart (chartOrigin f) (chartU f) (chartV f)

theorem chartU_unit (f : Fin 7) : spaceDot (chartU f) (chartU f) = 1 := by
  fin_cases f <;> dsimp [chartU, spaceDot] <;> nlinarith [rootTwo_sq]

theorem chartV_unit (f : Fin 7) : spaceDot (chartV f) (chartV f) = 1 := by
  fin_cases f <;> dsimp [chartV, spaceDot] <;>
    field_simp [ne_of_gt kiteHeight_pos, ne_of_gt rootThree_pos] <;>
      nlinarith [rootTwo_sq, kiteHeight_sq, rootThree_sq]

theorem chartU_chartV_orthogonal (f : Fin 7) : spaceDot (chartU f) (chartV f) = 0 := by
  fin_cases f <;> dsimp [chartU, chartV, spaceDot] <;> ring

theorem surfaceChart_isometric (f : Fin 7) (p q : Plane) :
    spatialEuclideanSq (surfaceChart f p) (surfaceChart f q) = euclideanSq p q :=
  spatialFrameChart_isometric _ _ _ (chartU_unit f) (chartV_unit f)
    (chartU_chartV_orthogonal f) p q

theorem surfaceChart_vertex (f : Fin 7) (v : Nat) (hv : v ∈ faceCycle f) :
    surfaceChart f (faceVertex f v) = surfacePoint v := by
  fin_cases f
  · simp [faceCycle, surfaceIncidence] at hv
    rcases hv with rfl | rfl | rfl | rfl <;>
      funext i <;> fin_cases i <;>
        dsimp [surfaceChart, spatialFrameChart, chartOrigin, chartU, chartV,
          faceVertex, surfacePoint, rawPoint, kiteA, kiteL, kiteR] <;>
            field_simp [ne_of_gt kiteHeight_pos] <;> ring
  · simp [faceCycle, surfaceIncidence] at hv
    rcases hv with rfl | rfl | rfl | rfl <;>
      funext i <;> fin_cases i <;>
        dsimp [surfaceChart, spatialFrameChart, chartOrigin, chartU, chartV,
          faceVertex, surfacePoint, rawPoint, kiteA, kiteL, kiteR] <;>
            field_simp [ne_of_gt kiteHeight_pos] <;> ring
  · simp [faceCycle, surfaceIncidence] at hv
    rcases hv with rfl | rfl | rfl | rfl <;>
      funext i <;> fin_cases i <;>
        dsimp [surfaceChart, spatialFrameChart, chartOrigin, chartU, chartV,
          faceVertex, surfacePoint, rawPoint, kiteA, kiteL, kiteR] <;>
            field_simp [ne_of_gt kiteHeight_pos] <;> ring
  · simp [faceCycle, surfaceIncidence] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;>
      funext i <;> fin_cases i <;>
        dsimp [surfaceChart, spatialFrameChart, chartOrigin, chartU, chartV,
          faceVertex, surfacePoint, rawPoint, pentagonX, pentagonZ, pentagonW] <;> ring
  · simp [faceCycle, surfaceIncidence] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;>
      funext i <;> fin_cases i <;>
        dsimp [surfaceChart, spatialFrameChart, chartOrigin, chartU, chartV,
          faceVertex, surfacePoint, rawPoint, pentagonX, pentagonZ, pentagonW] <;> ring
  · simp [faceCycle, surfaceIncidence] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;>
      funext i <;> fin_cases i <;>
        dsimp [surfaceChart, spatialFrameChart, chartOrigin, chartU, chartV,
          faceVertex, surfacePoint, rawPoint, pentagonX, pentagonZ, pentagonW] <;> ring
  · simp [faceCycle, surfaceIncidence] at hv
    rcases hv with rfl | rfl | rfl <;>
      funext i <;> fin_cases i <;>
        dsimp [surfaceChart, spatialFrameChart, chartOrigin, chartU, chartV,
          faceVertex, surfacePoint, rawPoint] <;>
            field_simp [ne_of_gt rootThree_pos] <;> ring

def Light (f : Fin 7) : Prop := f.val < 3

/-- Direct enumeration of original common labels leaves exactly the
four canonical hinge configurations proved geometrically above. -/
theorem mixed_hinge_cases (f g : Fin 7) (hf : Light f) (hg : ¬ Light g)
    (v : Nat) (hvf : v ∈ faceCycle f) (hvg : v ∈ faceCycle g) :
    g.val < 6 ∧
      ((faceVertex f v = 0 ∧ faceVertex g v = 0) ∨
       (faceVertex f v = 0 ∧ faceVertex g v = pentagonW) ∨
       (faceVertex f v = kiteL ∧ faceVertex g v = pentagonX) ∨
       (faceVertex f v = kiteR ∧ faceVertex g v = pentagonX)) := by
  fin_cases f <;> fin_cases g <;>
    norm_num [Light, faceCycle, surfaceIncidence] at hf hg hvf hvg
  all_goals
    rcases hvf with rfl | rfl | rfl | rfl <;>
      norm_num [faceVertex] at hvg ⊢

def OriginalHinge (place : Fin 7 → Plane → Plane) (f g : Fin 7) : Prop :=
  ∃ v, v ∈ faceCycle f ∧ v ∈ faceCycle g ∧
    place f (faceVertex f v) = place g (faceVertex g v)

theorem OriginalHinge.symm {place : Fin 7 → Plane → Plane} {f g : Fin 7}
    (h : OriginalHinge place f g) : OriginalHinge place g f := by
  obtain ⟨v, hvf, hvg, h⟩ := h
  exact ⟨v, hvg, hvf, h.symm⟩

theorem mixed_hinge_overlap (place : Fin 7 → Plane → Plane)
    (hrigid : ∀ f p q, euclideanSq (place f p) (place f q) = euclideanSq p q)
    (f g : Fin 7) (hf : Light f) (hg : ¬ Light g)
    (hhinge : OriginalHinge place f g) :
    (interior (place f '' planarRegion f) ∩
      interior (place g '' planarRegion g)).Nonempty := by
  obtain ⟨v, hvf, hvg, heq⟩ := hhinge
  obtain ⟨hg6, hcases⟩ := mixed_hinge_cases f g hf hg v hvf hvg
  have hrf : planarRegion f = kiteRegion := by
    simp [planarRegion, show f.val < 3 from hf]
  have hrg : planarRegion g = pentagonRegion := by
    simp only [Light] at hg
    simp [planarRegion, hg, hg6]
  rw [hrf, hrg]
  rcases hcases with ⟨hfv, hgv⟩ | ⟨hfv, hgv⟩ | ⟨hfv, hgv⟩ | ⟨hfv, hgv⟩
  · exact rigid_placements_overlap_at_Y (place f) (place g) (hrigid f) (hrigid g)
      (by simpa only [hfv, hgv] using heq)
  · exact rigid_placements_overlap_at_Y_other (place f) (place g) (hrigid f) (hrigid g)
      (by simpa only [hfv, hgv] using heq)
  · exact rigid_placements_overlap_at_X_left (place f) (place g) (hrigid f) (hrigid g)
      (by simpa only [hfv, hgv] using heq)
  · exact rigid_placements_overlap_at_X_right (place f) (place g) (hrigid f) (hrigid g)
      (by simpa only [hfv, hgv] using heq)

theorem originalHinge_preserves_color (place : Fin 7 → Plane → Plane)
    (hrigid : ∀ f p q, euclideanSq (place f p) (place f q) = euclideanSq p q)
    (hdis : ∀ f g, f ≠ g →
      Disjoint (interior (place f '' planarRegion f))
        (interior (place g '' planarRegion g)))
    {f g : Fin 7} (hhinge : OriginalHinge place f g) : Light f ↔ Light g := by
  constructor
  · intro hf
    by_contra hg
    have hne : f ≠ g := fun h => hg (h ▸ hf)
    obtain ⟨p, hpf, hpg⟩ := mixed_hinge_overlap place hrigid f g hf hg hhinge
    exact Set.disjoint_left.mp (hdis f g hne) hpf hpg
  · intro hg
    by_contra hf
    have hne : g ≠ f := fun h => hf (h ▸ hg)
    obtain ⟨p, hpg, hpf⟩ := mixed_hinge_overlap place hrigid g f hg hf hhinge.symm
    exact Set.disjoint_left.mp (hdis g f hne) hpg hpf

/-- No nonoverlapping rigid layout of the seven intact planar faces can
connect the light and dark groups by original vertex hinges. This also
rules out retained original edges, whose endpoints are original hinges. -/
theorem no_connected_original_hinge_layout
    (place : Fin 7 → Plane → Plane)
    (hrigid : ∀ f p q, euclideanSq (place f p) (place f q) = euclideanSq p q)
    (hdis : ∀ f g, f ≠ g →
      Disjoint (interior (place f '' planarRegion f))
        (interior (place g '' planarRegion g))) :
    ¬ (∀ f g, Relation.ReflTransGen (OriginalHinge place) f g) := by
  intro hconnected
  have hpath := hconnected (0 : Fin 7) (6 : Fin 7)
  have hcolor : ∀ g, Relation.ReflTransGen (OriginalHinge place) (0 : Fin 7) g → Light g := by
    intro g h
    induction h with
    | refl => decide
    | tail _ hstep ih => exact (originalHinge_preserves_color place hrigid hdis hstep).mp ih
  have hbad := hcolor 6 hpath
  norm_num [Light] at hbad

end Ununfoldability.Vertex.SevenFace

end
