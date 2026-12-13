module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part36

open CellComplex

def rows0 : List Attachment := [
  (1152, 937, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1153, 646, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1154, 645, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1155, 643, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1156, 604, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1157, 602, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1158, 1808, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1159, 898, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (1160, 1809, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1161, 565, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1162, 1810, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1163, 818, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1164, 817, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1165, 816, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1166, 510, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1167, 800, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (1168, 798, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1169, 508, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1170, 796, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1171, 794, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1172, 1811, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1173, 506, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1174, 791, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1175, 503, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (1176, 786, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1177, 697, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1178, 681, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1179, 679, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1180, 678, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1181, 959, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1182, 955, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1183, 938, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows3_checked : ∀ row ∈ rows3, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows : List Attachment :=
  rows0 ++ (
  rows1 ++ (
  rows2 ++ (
  rows3)))

theorem rows_checked : ∀ row ∈ rows, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  unfold rows
  refine List.forall_mem_append.mpr ⟨rows0_checked, ?_⟩
  refine List.forall_mem_append.mpr ⟨rows1_checked, ?_⟩
  refine List.forall_mem_append.mpr ⟨rows2_checked, ?_⟩
  exact rows3_checked

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part36
