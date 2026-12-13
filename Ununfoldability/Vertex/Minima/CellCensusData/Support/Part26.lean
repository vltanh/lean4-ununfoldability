module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part26

open CellComplex

def rows0 : List Attachment := [
  (832, 484, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (833, 482, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (834, 1771, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (835, 481, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (836, 1772, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (837, 1773, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (838, 694, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (839, 675, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (840, 669, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (841, 667, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (842, 964, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (843, 947, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (844, 944, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (845, 942, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (846, 927, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (847, 923, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (848, 918, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (849, 917, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (850, 916, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (851, 624, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (852, 908, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (853, 620, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (854, 552, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (855, 550, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (856, 549, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (857, 845, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (858, 843, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (859, 842, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (860, 840, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (861, 838, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (862, 836, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (863, 546, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part26
