module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.TriangulationData.Targets

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Triangulations

open CellComplex

def maps : List CellComplex.Complex := TriangulationData.targets.map fun t => ofIncidence t.incidence

def codes : List CellComplex.Code :=
  TriangulationData.targets.map fun t => Code.ofIncidence t.incidence

theorem maps_eq_codes : maps = codes.map Code.toComplex := by
  simp only [maps, codes, List.map_map, Function.comp_def, Code.toComplex_ofIncidence]

theorem codes_length : codes.length = 73 := by decide +kernel

def rows0 : List Attachment := [
  (0, 0, [0, 1, 2, 3]),
  (1, 2, [0, 1, 2, 3, 4]),
  (2, 8, [0, 1, 2, 3, 4, 5]),
  (3, 9, [0, 1, 2, 3, 4, 5]),
  (4, 39, [0, 1, 2, 3, 4, 5, 6]),
  (5, 40, [0, 1, 2, 3, 4, 5, 6]),
  (6, 41, [0, 1, 2, 3, 4, 5, 6]),
  (7, 42, [0, 1, 2, 3, 4, 5, 6])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck (codes.getD · default) 73 Maps.get 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (8, 43, [0, 1, 2, 3, 4, 5, 6]),
  (9, 287, [0, 1, 2, 3, 4, 5, 6, 7]),
  (10, 288, [0, 1, 2, 3, 4, 5, 6, 7]),
  (11, 289, [0, 1, 2, 3, 4, 5, 6, 7]),
  (12, 290, [0, 1, 2, 3, 4, 5, 6, 7]),
  (13, 291, [0, 1, 2, 3, 4, 5, 6, 7]),
  (14, 292, [0, 1, 2, 3, 4, 5, 6, 7]),
  (15, 293, [0, 1, 2, 3, 4, 5, 6, 7])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck (codes.getD · default) 73 Maps.get 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (16, 294, [0, 1, 2, 3, 4, 5, 6, 7]),
  (17, 295, [0, 1, 2, 3, 4, 5, 6, 7]),
  (18, 296, [0, 1, 2, 3, 4, 5, 6, 7]),
  (19, 297, [0, 1, 2, 3, 4, 5, 6, 7]),
  (20, 298, [0, 1, 2, 3, 4, 5, 6, 7]),
  (21, 299, [0, 1, 2, 3, 4, 5, 6, 7]),
  (22, 300, [0, 1, 2, 3, 4, 5, 6, 7]),
  (23, 2857, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck (codes.getD · default) 73 Maps.get 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (24, 2858, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (25, 2859, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (26, 2860, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (27, 2861, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (28, 2862, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (29, 2863, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (30, 2864, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (31, 2865, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows3_checked : ∀ row ∈ rows3, attachCheck (codes.getD · default) 73 Maps.get 2907 row = true := by
  decide +kernel

def rows4 : List Attachment := [
  (32, 2866, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (33, 2867, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (34, 2868, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (35, 2869, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (36, 2870, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (37, 2871, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (38, 2872, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (39, 2873, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows4_checked : ∀ row ∈ rows4, attachCheck (codes.getD · default) 73 Maps.get 2907 row = true := by
  decide +kernel

def rows5 : List Attachment := [
  (40, 2874, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (41, 2875, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (42, 2876, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (43, 2877, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (44, 2878, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (45, 2879, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (46, 2880, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (47, 2881, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows5_checked : ∀ row ∈ rows5, attachCheck (codes.getD · default) 73 Maps.get 2907 row = true := by
  decide +kernel

def rows6 : List Attachment := [
  (48, 2882, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (49, 2883, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (50, 2884, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (51, 2885, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (52, 2886, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (53, 2887, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (54, 2888, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (55, 2889, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows6_checked : ∀ row ∈ rows6, attachCheck (codes.getD · default) 73 Maps.get 2907 row = true := by
  decide +kernel

def rows7 : List Attachment := [
  (56, 2890, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (57, 2891, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (58, 2892, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (59, 2893, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (60, 2894, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (61, 2895, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (62, 2896, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (63, 2897, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows7_checked : ∀ row ∈ rows7, attachCheck (codes.getD · default) 73 Maps.get 2907 row = true := by
  decide +kernel

def rows8 : List Attachment := [
  (64, 2898, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (65, 2899, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (66, 2900, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (67, 2901, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (68, 2902, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (69, 2903, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (70, 2904, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (71, 2905, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows8_checked : ∀ row ∈ rows8, attachCheck (codes.getD · default) 73 Maps.get 2907 row = true := by
  decide +kernel

def rows9 : List Attachment := [
  (72, 2906, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows9_checked : ∀ row ∈ rows9, attachCheck (codes.getD · default) 73 Maps.get 2907 row = true := by
  decide +kernel

def rows : List Attachment :=
  rows0 ++ (
  rows1 ++ (
  rows2 ++ (
  rows3 ++ (
  rows4 ++ (
  rows5 ++ (
  rows6 ++ (
  rows7 ++ (
  rows8 ++ (
  rows9)))))))))

theorem rows_checked : ∀ row ∈ rows, attachCheck (codes.getD · default) 73 Maps.get 2907 row = true := by
  unfold rows
  refine List.forall_mem_append.mpr ⟨rows0_checked, ?_⟩
  refine List.forall_mem_append.mpr ⟨rows1_checked, ?_⟩
  refine List.forall_mem_append.mpr ⟨rows2_checked, ?_⟩
  refine List.forall_mem_append.mpr ⟨rows3_checked, ?_⟩
  refine List.forall_mem_append.mpr ⟨rows4_checked, ?_⟩
  refine List.forall_mem_append.mpr ⟨rows5_checked, ?_⟩
  refine List.forall_mem_append.mpr ⟨rows6_checked, ?_⟩
  refine List.forall_mem_append.mpr ⟨rows7_checked, ?_⟩
  refine List.forall_mem_append.mpr ⟨rows8_checked, ?_⟩
  exact rows9_checked

theorem rows_indices : rows.map Prod.fst = List.range maps.length := by
  decide +kernel

theorem represented (C : CellComplex.Complex) (hC : C ∈ maps) : Represented Maps.maps C := by
  rw [maps_eq_codes] at hC
  exact attachment_represented (source := codes.map Code.toComplex)
    (target := Maps.codes.map Code.toComplex) (by rw [← maps_eq_codes]; exact rows_indices)
    (fun row hr => attachCheck_sound (fun _ => rfl) codes_length Maps.get_eq Maps.codes_length
      (rows_checked row hr)) hC

end Ununfoldability.Vertex.Minima.CellCensusData.Triangulations
