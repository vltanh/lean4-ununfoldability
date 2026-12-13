module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part58

open CellComplex

def rows0 : List Attachment := [
  (1856, 2017, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1857, 2018, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1858, 2019, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1859, 2020, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1860, 1187, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1861, 1186, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1862, 1181, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1863, 1231, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (1864, 1229, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1865, 2021, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1866, 1222, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1867, 2022, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1868, 2023, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1869, 1235, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1870, 1234, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1871, 1215, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (1872, 1214, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1873, 1389, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1874, 1379, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1875, 1366, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1876, 1353, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1877, 1349, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1878, 1346, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1879, 1224, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (1880, 1223, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1881, 1212, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1882, 1211, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1883, 1210, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1884, 1204, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1885, 1152, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1886, 1138, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1887, 1129, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part58
