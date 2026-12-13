module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part67

open CellComplex

def rows0 : List Attachment := [
  (2144, 2144, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2145, 2145, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2146, 2146, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2147, 2147, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2148, 2148, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2149, 2149, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2150, 2150, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2151, 2151, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (2152, 2152, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2153, 2153, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2154, 2154, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2155, 2155, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2156, 2156, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2157, 2157, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2158, 2158, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2159, 2159, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (2160, 2160, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2161, 2161, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2162, 2162, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2163, 2163, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2164, 2164, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2165, 2165, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2166, 2166, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2167, 2167, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (2168, 2168, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2169, 2169, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2170, 2170, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2171, 2171, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2172, 2172, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2173, 2173, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2174, 2174, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2175, 2175, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part67
