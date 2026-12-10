module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part61

open CellComplex

def rows0 : List Attachment := [
  (1952, 1460, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1953, 2042, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1954, 1458, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1955, 1456, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1956, 2043, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1957, 1454, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1958, 2044, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1959, 1447, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, AttachmentValid Maps.maps SupportCatalogue.maps row := by
  decide +kernel

def rows1 : List Attachment := [
  (1960, 1446, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1961, 1445, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1962, 2045, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1963, 1443, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1964, 2046, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1965, 2047, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1966, 1335, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1967, 1334, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, AttachmentValid Maps.maps SupportCatalogue.maps row := by
  decide +kernel

def rows2 : List Attachment := [
  (1968, 2048, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1969, 1330, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1970, 1329, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1971, 1324, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1972, 1314, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1973, 1313, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1974, 2049, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1975, 2050, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, AttachmentValid Maps.maps SupportCatalogue.maps row := by
  decide +kernel

def rows3 : List Attachment := [
  (1976, 1508, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1977, 1507, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1978, 1506, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1979, 1499, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1980, 1497, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1981, 2051, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1982, 1429, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1983, 1427, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows3_checked : ∀ row ∈ rows3, AttachmentValid Maps.maps SupportCatalogue.maps row := by
  decide +kernel

def rows : List Attachment :=
  rows0 ++
  rows1 ++
  rows2 ++
  rows3

theorem rows_checked : ∀ row ∈ rows, AttachmentValid Maps.maps SupportCatalogue.maps row := by
  unfold rows
  refine List.forall_mem_append.mpr ⟨?_, rows3_checked⟩
  refine List.forall_mem_append.mpr ⟨?_, rows2_checked⟩
  refine List.forall_mem_append.mpr ⟨?_, rows1_checked⟩
  exact rows0_checked

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part61
