module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps
public import Ununfoldability.Vertex.Minima.SupportCatalogue

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Support.Part62

open CellComplex

def rows0 : List Attachment := [
  (1984, 1426, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1985, 1425, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1986, 1424, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1987, 1423, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1988, 1420, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1989, 2052, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1990, 2053, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1991, 1412, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows0_checked : ∀ row ∈ rows0, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows1 : List Attachment := [
  (1992, 1410, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1993, 1284, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1994, 1283, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1995, 1282, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1996, 2054, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1997, 2055, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1998, 1280, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (1999, 2056, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows1_checked : ∀ row ∈ rows1, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows2 : List Attachment := [
  (2000, 2057, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2001, 2058, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2002, 2059, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2003, 2060, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2004, 2061, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2005, 2062, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2006, 2063, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2007, 1516, [0, 1, 2, 3, 4, 5, 6, 7, 8])
]

theorem rows2_checked : ∀ row ∈ rows2, attachCheck Maps.get 2907 (SupportCatalogue.codes.getD · default) 2907 row = true := by
  decide +kernel

def rows3 : List Attachment := [
  (2008, 1514, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2009, 1504, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2010, 2064, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2011, 1473, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2012, 1471, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2013, 1466, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2014, 2065, [0, 1, 2, 3, 4, 5, 6, 7, 8]),
  (2015, 2066, [0, 1, 2, 3, 4, 5, 6, 7, 8])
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

end Ununfoldability.Vertex.Minima.CellCensusData.Support.Part62
