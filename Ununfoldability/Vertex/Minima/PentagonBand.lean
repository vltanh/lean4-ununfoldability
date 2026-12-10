module

public import Ununfoldability.Vertex.PentagonCorners
public import Ununfoldability.Vertex.Minima.CornerExclusion

@[expose] public section

noncomputable section

/-!
# Actual three-pentagon bands are impossible

Each band face has the original boundary `outer i, inner i, inner (i+1),
outer (i+1), tip i`, with triangular hull consisting of the two outer
vertices and the tip. Reversing a boundary traversal is allowed, but the
filled face, its chart, and its intersection with every other face remain
the actual ones of the surface.

The proof derives backward corners and complementary-notch coefficients
from the polygon regions. A three-face count rules out a wholly flat notch;
the strict contraction maximum principle then puts every original vertex
in one proper affine plane. Uncompiled draft.
-/

namespace Ununfoldability.Vertex.Minima

open Set

def bandNext (i : Fin 3) : Fin 3 := ⟨(i.val + 1) % 3, by omega⟩
def bandPrev (i : Fin 3) : Fin 3 := ⟨(i.val + 2) % 3, by omega⟩

theorem bandNext_ne (i : Fin 3) : bandNext i ≠ i := by
  fin_cases i <;> decide

@[simp] theorem bandNext_prev (i : Fin 3) : bandNext (bandPrev i) = i := by
  fin_cases i <;> decide

@[simp] theorem bandPrev_next (i : Fin 3) : bandPrev (bandNext i) = i := by
  fin_cases i <;> decide

def orientedFaceCycle (S : PolyhedralSurface) (f : Fin S.incidence.faces.length)
    (reverse : Bool) : List Nat :=
  if reverse then (S.incidence.faces.getD f.val []).reverse
  else S.incidence.faces.getD f.val []

def orientedFacePolygon (S : PolyhedralSurface) (f : Fin S.incidence.faces.length) :
    (reverse : Bool) → PolygonRegion (orientedFaceCycle S f reverse)
  | false => S.polygon f
  | true => (S.polygon f).reverse

@[simp] theorem orientedFacePolygon_region (S : PolyhedralSurface)
    (f : Fin S.incidence.faces.length) (reverse : Bool) :
    (orientedFacePolygon S f reverse).region = (S.polygon f).region := by
  cases reverse <;> rfl

@[simp] theorem orientedFacePolygon_vertex (S : PolyhedralSurface)
    (f : Fin S.incidence.faces.length) (reverse : Bool) (v : Nat) :
    (orientedFacePolygon S f reverse).vertex v = (S.polygon f).vertex v := by
  cases reverse <;> rfl

@[simp] theorem mem_orientedFaceCycle (S : PolyhedralSurface)
    (f : Fin S.incidence.faces.length) (reverse : Bool) (v : Nat) :
    v ∈ orientedFaceCycle S f reverse ↔ v ∈ S.incidence.faces.getD f.val [] := by
  cases reverse <;> simp [orientedFaceCycle]

theorem orientedFace_chart_vertex (S : PolyhedralSurface)
    (f : Fin S.incidence.faces.length) (reverse : Bool) (v : Nat)
    (hv : v ∈ orientedFaceCycle S f reverse) :
    S.chart f ((orientedFacePolygon S f reverse).vertex v) = S.point v := by
  rw [orientedFacePolygon_vertex]
  exact S.chart_vertex f v ((mem_orientedFaceCycle S f reverse v).mp hv)

/-- All fields are actual face/label incidence, choice of boundary
orientation, or containment in the actual hull triangle. In particular,
neither backward corners nor notch coefficients are fields. -/
structure TriangularPentagonBand (S : PolyhedralSurface) where
  face : Fin 3 → Fin S.incidence.faces.length
  face_injective : Function.Injective face
  reverse : Fin 3 → Bool
  inner : Fin 3 → Nat
  outer : Fin 3 → Nat
  tip : Fin 3 → Nat
  pentagon : ∀ i : Fin 3,
    TriangularHullPentagon (orientedFacePolygon S (face i) (reverse i))
      (outer i) (inner i) (inner (bandNext i)) (outer (bandNext i)) (tip i)
  covers : ∀ v < S.incidence.vertices,
    ∃ i : Fin 3, v ∈ S.incidence.faces.getD (face i).val []

namespace TriangularPentagonBand

variable {S : PolyhedralSurface} (B : TriangularPentagonBand S)

abbrev polygon (i : Fin 3) := orientedFacePolygon S (B.face i) (B.reverse i)

theorem chart_vertex (i : Fin 3) (v : Nat)
    (hv : v ∈ orientedFaceCycle S (B.face i) (B.reverse i)) :
    S.chart (B.face i) ((B.polygon i).vertex v) = S.point v :=
  orientedFace_chart_vertex S (B.face i) (B.reverse i) v hv

private theorem cross_rays_impossible (i : Fin 3) :
    ¬ (ReverseRay (B.polygon i) (B.inner (bandNext i)) (B.outer (bandNext i)) ∧
      ReverseRay (B.polygon (bandNext i)) (B.inner (bandNext i)) (B.outer (bandNext i))) := by
  rintro ⟨hfirst, hsecond⟩
  let j := bandNext i
  have hfaces : B.face i ≠ B.face j := by
    intro heq
    exact bandNext_ne i (B.face_injective heq).symm
  have hlabels : B.inner j ≠ B.outer j :=
    ((B.pentagon i).corner_y.center_distinct (B.polygon i).cycle_nodup
      (B.polygon i).cycle_length_ge_three).2
  have hvfirst : B.inner j ∈ S.incidence.faces.getD (B.face i).val [] :=
    (mem_orientedFaceCycle S (B.face i) (B.reverse i) _).mp
      (B.pentagon i).corner_y.center_mem
  have hwfirst : B.outer j ∈ S.incidence.faces.getD (B.face i).val [] :=
    (mem_orientedFaceCycle S (B.face i) (B.reverse i) _).mp
      (B.pentagon i).corner_b.center_mem
  have hvsecond : B.inner j ∈ S.incidence.faces.getD (B.face j).val [] :=
    (mem_orientedFaceCycle S (B.face j) (B.reverse j) _).mp
      (B.pentagon j).corner_x.center_mem
  have hwsecond : B.outer j ∈ S.incidence.faces.getD (B.face j).val [] :=
    (mem_orientedFaceCycle S (B.face j) (B.reverse j) _).mp
      (B.pentagon j).corner_a.center_mem
  have hpoints : S.point (B.inner j) ≠ S.point (B.outer j) := by
    intro heq
    exact hlabels (S.point_injective
      (Finset.mem_range.mpr (S.face_labels_bounded (B.face i) _ hvfirst))
      (Finset.mem_range.mpr (S.face_labels_bounded (B.face i) _ hwfirst)) heq)
  apply shared_edge_reverse_rays_impossible (B.polygon i) (B.polygon j)
    (B.inner j) (B.outer j) hfirst hsecond
    (S.chart (B.face i)) (S.chart (B.face j))
    (S.point (B.inner j)) (S.point (B.outer j)) hpoints
    (B.chart_vertex i _ (B.pentagon i).corner_y.center_mem)
    (B.chart_vertex i _ (B.pentagon i).corner_b.center_mem)
    (B.chart_vertex j _ (B.pentagon j).corner_x.center_mem)
    (B.chart_vertex j _ (B.pentagon j).corner_a.center_mem)
  simpa only [polygon, orientedFacePolygon_region] using
    surface_intersection_subset_common_edge S (B.face i) (B.face j) hfaces
      (B.inner j) (B.outer j) hlabels hvfirst hwfirst hvsecond hwsecond

private theorem three_choices_exclusive (first second : Fin 3 → Prop)
    (heach : ∀ i, first i ∨ second i)
    (hcross : ∀ i, ¬ (second i ∧ first (bandNext i))) :
    ∀ i, ¬ (first i ∧ second i) := by
  have h0 := heach 0
  have h1 := heach 1
  have h2 := heach 2
  have hc0 := hcross 0
  have hc1 := hcross 1
  have hc2 := hcross 2
  change ¬ (second 0 ∧ first 1) at hc0
  change ¬ (second 1 ∧ first 2) at hc1
  change ¬ (second 2 ∧ first 0) at hc2
  intro i
  fin_cases i <;> tauto

/-- Three actual pentagons and three shared inner endpoints force at
most one backward omitted corner in every pentagon. -/
theorem not_both_backward (i : Fin 3) :
    ¬ (BothReverseRays (B.polygon i) (B.inner i) (B.outer i) (B.inner (bandNext i)) ∧
      BothReverseRays (B.polygon i) (B.inner (bandNext i)) (B.inner i) (B.outer (bandNext i))) := by
  apply three_choices_exclusive
    (fun j => BothReverseRays (B.polygon j) (B.inner j) (B.outer j) (B.inner (bandNext j)))
    (fun j => BothReverseRays (B.polygon j) (B.inner (bandNext j)) (B.inner j) (B.outer (bandNext j)))
    (fun j => (B.pentagon j).backward_dichotomy) _ i
  intro j hpair
  exact B.cross_rays_impossible j ⟨hpair.1.right_ray, hpair.2.left_ray⟩

private theorem map_combination (i : Fin 3) (v a b c : Nat) (α β γ : ℝ)
    (hv : v ∈ orientedFaceCycle S (B.face i) (B.reverse i))
    (ha : a ∈ orientedFaceCycle S (B.face i) (B.reverse i))
    (hb : b ∈ orientedFaceCycle S (B.face i) (B.reverse i))
    (hc : c ∈ orientedFaceCycle S (B.face i) (B.reverse i))
    (hsum : α + β + γ = 1)
    (hpoint : (B.polygon i).vertex v = α • (B.polygon i).vertex a +
      β • (B.polygon i).vertex b + γ • (B.polygon i).vertex c) :
    S.point v = α • S.point a + β • S.point b + γ • S.point c := by
  have hmap := affine_map_of_three_point_combination (S.chart (B.face i)) hsum hpoint
  simpa only [B.chart_vertex i v hv, B.chart_vertex i a ha,
    B.chart_vertex i b hb, B.chart_vertex i c hc] using hmap

/-- At each inner vertex at least one incident band face omits the
backward extension of their shared outer edge, hence gives a contraction
toward the two outer endpoints and the other inner vertex. -/
theorem contraction_relations (i : Fin 3) :
    ∃ left right next : Fin 3, ∃ α β γ : ℝ,
      0 < α ∧ 0 < β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
        S.point (B.inner i) = α • S.point (B.outer left) +
          β • S.point (B.outer right) + γ • S.point (B.inner next) := by
  classical
  have hcross := B.cross_rays_impossible (bandPrev i)
  rw [bandNext_prev] at hcross
  rcases not_and_or.mp hcross with hprev | hcurrent
  · have hd := (B.pentagon (bandPrev i)).reverse
    rw [bandNext_prev] at hd
    obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hpoint⟩ := hd.weak_notch_coefficients hprev
    refine ⟨i, bandPrev i, bandPrev i, α, β, γ, hα, hβ, hγ, hsum, ?_⟩
    apply B.map_combination (bandPrev i) _ _ _ _ α β γ
    · simpa only [bandNext_prev] using (B.pentagon (bandPrev i)).corner_y.center_mem
    · simpa only [bandNext_prev] using (B.pentagon (bandPrev i)).corner_b.center_mem
    · exact (B.pentagon (bandPrev i)).corner_a.center_mem
    · exact (B.pentagon (bandPrev i)).corner_x.center_mem
    · exact hsum
    · exact hpoint
  · obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hpoint⟩ :=
      (B.pentagon i).weak_notch_coefficients hcurrent
    refine ⟨i, bandNext i, bandNext i, α, β, γ, hα, hβ, hγ, hsum, ?_⟩
    exact B.map_combination i _ _ _ _ α β γ
      (B.pentagon i).corner_x.center_mem (B.pentagon i).corner_a.center_mem
      (B.pentagon i).corner_b.center_mem (B.pentagon i).corner_y.center_mem hsum hpoint

/-- The band geometry forces every original vertex to have height zero
whenever the three outer vertices do. -/
theorem heights_zero (height : Space →ᵃ[ℝ] ℝ)
    (houter : ∀ i : Fin 3, height (S.point (B.outer i)) = 0) :
    ∀ v < S.incidence.vertices, height (S.point v) = 0 := by
  classical
  choose left right next α β γ hα hβ hγ hsum hpoint using B.contraction_relations
  have hinner : ∀ i : Fin 3, height (S.point (B.inner i)) = 0 := by
    apply notch_band_heights_zero (fun i => height (S.point (B.outer i)))
      (fun i => height (S.point (B.inner i))) left right next α β γ
      houter hα hβ hγ hsum
    intro i
    exact affine_height_of_three_point_combination height (hsum i) (hpoint i)
  have htip : ∀ i : Fin 3, height (S.point (B.tip i)) = 0 := by
    intro i
    obtain ⟨v, hv, a, b, c, ha, hb, hc, hsum', hpoint'⟩ :=
      (B.pentagon i).exists_positive_tip_coefficient (B.not_both_backward i)
    have hvmem : v ∈ orientedFaceCycle S (B.face i) (B.reverse i) := by
      rcases hv with rfl | rfl
      · exact (B.pentagon i).corner_x.center_mem
      · exact (B.pentagon i).corner_y.center_mem
    have hvzero : height (S.point v) = 0 := by
      rcases hv with rfl | rfl
      · exact hinner i
      · exact hinner (bandNext i)
    have hspatial := B.map_combination i v _ _ _ a b c hvmem
      (B.pentagon i).corner_a.center_mem (B.pentagon i).corner_b.center_mem
      (B.pentagon i).c_mem hsum' hpoint'
    have heq := affine_height_of_three_point_combination height hsum' hspatial
    rw [hvzero, houter i, houter (bandNext i), mul_zero, mul_zero, zero_add] at heq
    have hzero : c * height (S.point (B.tip i)) = 0 := by
      simpa only [zero_add] using heq.symm
    exact (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hc)
  intro v hv
  obtain ⟨i, hvi⟩ := B.covers v hv
  have hvoriented : v ∈ orientedFaceCycle S (B.face i) (B.reverse i) :=
    (mem_orientedFaceCycle S (B.face i) (B.reverse i) v).mpr hvi
  have hplanar := (B.pentagon i).hull_containment ((B.polygon i).vertex_mem v hvoriented)
  have hspatial := Set.mem_image_of_mem (S.chart (B.face i)) hplanar
  rw [(S.chart (B.face i)).image_convexHull] at hspatial
  simp only [Set.image_insert_eq, Set.image_singleton,
    B.chart_vertex i v hvoriented,
    B.chart_vertex i _ (B.pentagon i).corner_a.center_mem,
    B.chart_vertex i _ (B.pentagon i).corner_b.center_mem,
    B.chart_vertex i _ (B.pentagon i).c_mem] at hspatial
  apply affine_height_zero_on_convexHull height _ hspatial
  intro p hp
  rcases hp with rfl | rfl | rfl
  · exact houter i
  · exact houter (bandNext i)
  · exact htip i

end TriangularPentagonBand

/-- The actual filled polygons, exact face intersections, and full
three-dimensional span exclude the complete three-pentagon band. -/
theorem triangularPentagonBand_impossible (S : PolyhedralSurface)
    (B : TriangularPentagonBand S) : False := by
  classical
  let reference := affineSpan ℝ
    ({S.point (B.outer 0), S.point (B.outer 1), S.point (B.outer 2)} : Set Space)
  have hne : (reference : Set Space).Nonempty :=
    ⟨S.point (B.outer 0), subset_affineSpan ℝ _ (by simp)⟩
  obtain ⟨height, hnonconstant, hzero⟩ :=
    exists_affine_height_zero_on_proper_subspace reference hne
      (affineSpan_triangle_space_ne_top _ _ _)
  have houter : ∀ i : Fin 3, height (S.point (B.outer i)) = 0 := by
    intro i
    apply hzero
    apply subset_affineSpan ℝ
    fin_cases i <;> simp
  have hall := B.heights_zero height houter
  have heq : height = AffineMap.const ℝ Space (0 : ℝ) := by
    apply AffineMap.ext_on S.full_span
    rintro p ⟨v, hv, rfl⟩
    exact hall v (Finset.mem_range.mp hv)
  apply hnonconstant
  rw [heq, AffineMap.const_linear]

end Ununfoldability.Vertex.Minima

end
