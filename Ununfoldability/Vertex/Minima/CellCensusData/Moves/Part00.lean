module

public import Ununfoldability.Vertex.Minima.CellCensusData.Maps

@[expose] public section

/-! Literal uncompiled cell-census witnesses. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.CellCensusData.Moves.Part00

open CellComplex

def rows0 : List (Nat × List CodeMove) := [
  (0, [((0, 1), .blocked [2, 3] [0]), ((0, 2), .blocked [1, 3] [0]), ((0, 3), .blocked [1, 2] [0]), ((1, 2), .blocked [0, 3] [1]), ((1, 3), .blocked [0, 2] [1]), ((2, 3), .blocked [0, 1] [2])]),
  (1, [((0, 1), .blocked [2, 4] [0, 3]), ((0, 3), .blocked [1, 4] [0]), ((0, 4), .blocked [1, 3] [0]), ((1, 2), .blocked [0, 4] [1]), ((1, 4), .blocked [0, 2] [1]), ((2, 3), .blocked [0, 4] [1, 2]), ((2, 4), .blocked [1, 3] [0, 4]), ((3, 4), .blocked [0, 2] [1, 4])]),
  (2, [((0, 1), .blocked [3, 4] [0]), ((0, 3), .blocked [1, 4] [0]), ((0, 4), .blocked [1, 3] [0]), ((1, 2), .blocked [3, 4] [0, 1]), ((1, 3), .target 1 [0, 1, 2, 3, 4]), ((1, 4), .target 1 [0, 1, 2, 4, 3]), ((2, 3), .blocked [1, 4] [0, 3]), ((2, 4), .blocked [1, 3] [0, 4]), ((3, 4), .target 1 [0, 4, 2, 3, 1])]),
  (3, [((0, 1), .blocked [2, 3] [0]), ((0, 2), .blocked [1, 3] [0]), ((0, 3), .blocked [1, 2] [0]), ((1, 4), .blocked [0, 5] [1]), ((1, 5), .blocked [0, 4] [1]), ((2, 3), .blocked [0, 4] [1, 2, 5]), ((2, 5), .blocked [0, 3] [1, 4, 5]), ((3, 4), .blocked [0, 2] [1, 4, 5]), ((4, 5), .blocked [1, 2] [0, 3, 4])])
]

theorem rows0_checked : ∀ row ∈ rows0, movesCheck Maps.get 2907 (Maps.get row.1) row.2 = true := by
  decide +kernel

def rows1 : List (Nat × List CodeMove) := [
  (4, [((0, 1), .blocked [2, 5] [0, 3, 4]), ((0, 4), .blocked [1, 5] [0]), ((0, 5), .blocked [1, 4] [0]), ((1, 2), .blocked [0, 5] [1]), ((1, 5), .blocked [0, 2] [1]), ((2, 3), .blocked [0, 5] [1, 2]), ((2, 5), .blocked [1, 3] [0, 4, 5]), ((3, 4), .blocked [0, 5] [1, 2, 3]), ((3, 5), .blocked [2, 4] [0, 1, 5]), ((4, 5), .blocked [0, 3] [1, 2, 5])]),
  (5, [((0, 1), .blocked [2, 5] [0]), ((0, 2), .blocked [1, 4] [0, 5]), ((0, 5), .blocked [1, 2] [0]), ((1, 2), .target 3 [0, 2, 1, 5, 4, 3]), ((1, 3), .blocked [2, 4] [0, 1, 5]), ((1, 5), .blocked [0, 4] [1, 2, 3]), ((2, 3), .blocked [1, 4] [0, 2, 5]), ((2, 4), .blocked [3, 5] [0, 1, 2]), ((3, 4), .blocked [1, 2] [0, 4, 5]), ((4, 5), .blocked [0, 1] [2, 3, 4])]),
  (6, [((0, 2), .blocked [4, 5] [0]), ((0, 4), .blocked [2, 5] [0]), ((0, 5), .blocked [2, 4] [0]), ((1, 3), .blocked [2, 4] [0, 1, 5]), ((1, 4), .blocked [3, 5] [0, 2, 4]), ((1, 5), .blocked [2, 4] [0, 5]), ((2, 3), .blocked [1, 4] [0, 2, 5]), ((2, 4), .target 5 [0, 3, 5, 4, 2, 1]), ((2, 5), .target 4 [0, 3, 1, 2, 5, 4]), ((3, 4), .blocked [1, 2] [0, 4, 5]), ((4, 5), .target 5 [0, 4, 1, 3, 2, 5])]),
  (7, [((0, 1), .blocked [4, 5] [0, 2, 3]), ((0, 2), .blocked [4, 5] [0, 1]), ((0, 4), .target 5 [0, 5, 2, 3, 4, 1]), ((0, 5), .target 5 [0, 5, 2, 3, 1, 4]), ((1, 4), .blocked [0, 5] [1]), ((1, 5), .blocked [0, 4] [1]), ((2, 3), .blocked [4, 5] [0, 1, 2]), ((2, 4), .target 5 [1, 0, 3, 4, 5, 2]), ((2, 5), .target 5 [1, 0, 3, 4, 2, 5]), ((3, 4), .blocked [2, 5] [0, 1, 4]), ((3, 5), .blocked [2, 4] [0, 1, 5])])
]

theorem rows1_checked : ∀ row ∈ rows1, movesCheck Maps.get 2907 (Maps.get row.1) row.2 = true := by
  decide +kernel

def rows2 : List (Nat × List CodeMove) := [
  (8, [((0, 1), .blocked [4, 5] [0, 2, 3]), ((0, 2), .blocked [4, 5] [0, 1]), ((0, 4), .target 6 [1, 3, 5, 0, 2, 4]), ((0, 5), .target 6 [3, 1, 2, 0, 4, 5]), ((1, 4), .blocked [0, 5] [1]), ((1, 5), .blocked [0, 4] [1]), ((2, 3), .blocked [4, 5] [0, 1, 2]), ((2, 4), .target 6 [2, 0, 3, 1, 5, 4]), ((2, 5), .target 6 [2, 0, 3, 1, 4, 5]), ((3, 4), .blocked [2, 5] [0, 1, 4]), ((3, 5), .blocked [2, 4] [0, 1, 5]), ((4, 5), .target 7 [0, 1, 2, 3, 4, 5])]),
  (9, [((0, 1), .target 7 [3, 1, 4, 0, 2, 5]), ((0, 2), .target 7 [3, 5, 1, 0, 4, 2]), ((0, 4), .target 7 [1, 0, 4, 2, 3, 5]), ((0, 5), .target 7 [1, 5, 0, 2, 4, 3]), ((1, 2), .target 7 [4, 3, 1, 5, 0, 2]), ((1, 3), .target 7 [0, 1, 4, 3, 2, 5]), ((1, 5), .target 7 [5, 1, 0, 4, 2, 3]), ((2, 3), .target 7 [0, 4, 1, 3, 5, 2]), ((2, 4), .target 7 [4, 0, 1, 5, 3, 2]), ((3, 4), .target 7 [0, 2, 4, 3, 1, 5]), ((3, 5), .target 7 [0, 4, 2, 3, 5, 1]), ((4, 5), .target 7 [4, 0, 2, 5, 3, 1])]),
  (10, [((0, 4), .blocked [2, 5] [0, 1, 3, 6]), ((0, 5), .blocked [1, 4] [0, 2, 3, 6]), ((0, 6), .blocked [1, 2] [0, 4, 5]), ((1, 3), .blocked [2, 6] [0, 1, 4, 5]), ((1, 5), .blocked [0, 2] [1, 3, 6]), ((1, 6), .blocked [3, 5] [0, 2, 4, 6]), ((2, 3), .blocked [1, 6] [0, 2, 4, 5]), ((2, 4), .blocked [0, 1] [2, 3, 6]), ((2, 6), .blocked [3, 4] [0, 1, 5, 6]), ((3, 6), .blocked [1, 2] [0, 4, 5, 6]), ((4, 5), .blocked [0, 1] [2, 3, 4, 6])]),
  (11, [((0, 1), .blocked [3, 4] [0, 2, 5, 6]), ((0, 2), .blocked [3, 5] [0, 1, 4, 6]), ((0, 4), .blocked [1, 6] [0, 2, 3, 5]), ((0, 5), .blocked [2, 6] [0, 1, 3, 4]), ((1, 3), .blocked [0, 4] [1]), ((1, 4), .blocked [0, 3] [1]), ((2, 3), .blocked [0, 5] [1, 3, 4, 6]), ((2, 5), .blocked [0, 3] [1, 4, 5, 6]), ((3, 6), .blocked [1, 2] [0, 4, 5, 6]), ((4, 6), .blocked [0, 1] [2, 3, 5, 6]), ((5, 6), .blocked [0, 2] [1, 3, 4, 6])])
]

theorem rows2_checked : ∀ row ∈ rows2, movesCheck Maps.get 2907 (Maps.get row.1) row.2 = true := by
  decide +kernel

def rows3 : List (Nat × List CodeMove) := [
  (12, [((0, 3), .blocked [1, 2] [0, 4, 5, 6]), ((0, 5), .blocked [3, 6] [0]), ((0, 6), .blocked [1, 5] [0, 2, 3, 4]), ((1, 2), .blocked [3, 4] [0, 1, 5, 6]), ((1, 3), .blocked [0, 2] [1, 4, 5, 6]), ((1, 4), .blocked [2, 5] [0, 1, 3, 6]), ((1, 5), .target 10 [4, 6, 3, 2, 1, 5, 0]), ((1, 6), .blocked [0, 5] [1, 2, 3, 4]), ((2, 3), .blocked [0, 1] [2, 4, 5, 6]), ((2, 4), .blocked [0, 1] [2, 3]), ((4, 5), .blocked [0, 1] [2, 3, 4]), ((5, 6), .blocked [0, 1] [2, 3, 4, 5])]),
  (13, [((0, 3), .blocked [1, 2] [0, 4, 5, 6]), ((0, 4), .blocked [3, 6] [0]), ((0, 6), .blocked [1, 4] [0, 2, 3]), ((1, 2), .blocked [3, 4] [0, 1, 5, 6]), ((1, 3), .blocked [0, 2] [1, 4, 5, 6]), ((1, 4), .target 11 [6, 0, 1, 4, 3, 2, 5]), ((1, 5), .blocked [4, 6] [0, 1, 2, 3]), ((1, 6), .blocked [0, 5] [1, 2, 3, 4]), ((2, 3), .blocked [0, 1] [2, 4, 5, 6]), ((2, 4), .blocked [0, 1] [2, 3]), ((4, 5), .blocked [0, 1] [2, 3, 4]), ((5, 6), .blocked [0, 1] [2, 3, 4, 5])]),
  (14, [((0, 3), .blocked [1, 2] [0, 4, 5, 6]), ((0, 4), .blocked [2, 5] [0, 1, 3, 6]), ((0, 5), .target 11 [6, 0, 1, 4, 3, 2, 5]), ((0, 6), .blocked [1, 5] [0, 2, 3, 4]), ((1, 2), .blocked [3, 4] [0, 1, 5, 6]), ((1, 3), .blocked [0, 2] [1, 4, 5, 6]), ((1, 5), .target 10 [6, 5, 4, 0, 2, 3, 1]), ((1, 6), .blocked [0, 5] [1, 2, 3, 4]), ((2, 3), .blocked [0, 1] [2, 4, 5, 6]), ((2, 4), .blocked [0, 1] [2, 3]), ((4, 5), .blocked [0, 1] [2, 3, 4]), ((5, 6), .blocked [0, 1] [2, 3, 4, 5])]),
  (15, [((0, 3), .blocked [1, 2] [0, 4, 5, 6]), ((0, 4), .target 10 [4, 6, 3, 2, 1, 5, 0]), ((0, 5), .blocked [4, 6] [0, 1, 2, 3]), ((0, 6), .blocked [1, 5] [0, 2, 3, 4]), ((1, 2), .blocked [3, 4] [0, 1, 5, 6]), ((1, 3), .blocked [0, 2] [1, 4, 5, 6]), ((1, 4), .target 10 [6, 5, 4, 0, 2, 3, 1]), ((1, 6), .blocked [0, 4] [1, 2, 3]), ((2, 3), .blocked [0, 1] [2, 4, 5, 6]), ((2, 4), .blocked [0, 1] [2, 3]), ((4, 5), .blocked [0, 1] [2, 3, 4]), ((5, 6), .blocked [0, 1] [2, 3, 4, 5])])
]

theorem rows3_checked : ∀ row ∈ rows3, movesCheck Maps.get 2907 (Maps.get row.1) row.2 = true := by
  decide +kernel

def rows4 : List (Nat × List CodeMove) := [
  (16, [((0, 1), .blocked [3, 6] [0]), ((0, 3), .blocked [1, 2] [0, 4, 5, 6]), ((0, 6), .blocked [1, 2] [0, 3]), ((1, 2), .blocked [3, 4] [0, 1, 5, 6]), ((1, 3), .blocked [0, 2] [1, 4, 5, 6]), ((1, 4), .blocked [2, 5] [0, 1, 3, 6]), ((1, 5), .blocked [4, 6] [0, 1, 2, 3]), ((1, 6), .blocked [0, 5] [1, 2, 3, 4]), ((2, 3), .blocked [0, 1] [2, 4, 5, 6]), ((2, 4), .blocked [0, 1] [2, 3]), ((4, 5), .blocked [0, 1] [2, 3, 4]), ((5, 6), .blocked [0, 1] [2, 3, 4, 5])]),
  (17, [((0, 4), .blocked [2, 5] [0, 1, 3, 6]), ((0, 5), .blocked [4, 6] [0]), ((0, 6), .blocked [2, 5] [0, 4]), ((1, 2), .blocked [3, 4] [0, 1, 5, 6]), ((1, 3), .blocked [2, 6] [0, 1, 4, 5]), ((1, 5), .blocked [2, 6] [0, 4, 5]), ((1, 6), .target 10 [3, 0, 4, 5, 2, 6, 1]), ((2, 3), .blocked [1, 4] [0, 3, 5, 6]), ((2, 4), .blocked [0, 5] [1, 2, 3, 6]), ((3, 6), .blocked [1, 2] [0, 4, 5, 6]), ((4, 5), .blocked [0, 2] [1, 3, 5, 6]), ((5, 6), .target 10 [5, 6, 2, 3, 4, 0, 1])]),
  (18, [((0, 3), .blocked [4, 6] [0]), ((0, 4), .blocked [2, 5] [0, 1, 3, 6]), ((0, 6), .blocked [3, 4] [0]), ((1, 2), .blocked [3, 4] [0, 1, 5, 6]), ((1, 3), .target 11 [1, 5, 6, 4, 3, 2, 0]), ((1, 5), .blocked [4, 6] [0, 1, 2, 3]), ((1, 6), .target 11 [1, 5, 2, 0, 3, 6, 4]), ((2, 3), .blocked [1, 4] [0, 3, 5, 6]), ((2, 4), .blocked [0, 5] [1, 2, 3, 6]), ((3, 6), .target 11 [6, 0, 1, 4, 3, 2, 5]), ((4, 5), .blocked [0, 2] [1, 3, 5, 6]), ((5, 6), .blocked [1, 4] [0, 2, 3, 6])]),
  (19, [((0, 3), .blocked [1, 4] [0, 5, 6]), ((0, 5), .blocked [3, 6] [0]), ((0, 6), .blocked [1, 5] [0, 2, 3, 4]), ((1, 2), .blocked [3, 4] [0, 1, 5, 6]), ((1, 3), .target 10 [5, 2, 3, 1, 6, 0, 4]), ((1, 4), .target 10 [0, 2, 3, 6, 1, 5, 4]), ((1, 6), .blocked [0, 4] [1, 2, 3]), ((2, 3), .blocked [1, 4] [0, 3, 5, 6]), ((2, 4), .blocked [1, 3] [0, 4, 5, 6]), ((3, 4), .target 10 [4, 6, 3, 2, 1, 5, 0]), ((4, 5), .blocked [0, 1] [2, 3, 4]), ((5, 6), .blocked [0, 1] [2, 3, 4, 5])])
]

theorem rows4_checked : ∀ row ∈ rows4, movesCheck Maps.get 2907 (Maps.get row.1) row.2 = true := by
  decide +kernel

def rows5 : List (Nat × List CodeMove) := [
  (20, [((0, 3), .blocked [1, 2] [0, 4, 5, 6]), ((0, 4), .target 12 [0, 1, 2, 3, 4, 5, 6]), ((0, 5), .target 13 [0, 1, 2, 3, 4, 5, 6]), ((0, 6), .blocked [1, 5] [0, 2, 3, 4]), ((1, 2), .blocked [3, 4] [0, 1, 5, 6]), ((1, 3), .blocked [0, 2] [1, 4, 5, 6]), ((1, 4), .target 14 [0, 1, 2, 3, 4, 5, 6]), ((1, 5), .target 15 [0, 1, 2, 3, 4, 5, 6]), ((1, 6), .blocked [0, 5] [1, 2, 3, 4]), ((2, 3), .blocked [0, 1] [2, 4, 5, 6]), ((2, 4), .blocked [0, 1] [2, 3]), ((4, 5), .blocked [0, 1] [2, 3, 4]), ((5, 6), .blocked [0, 1] [2, 3, 4, 5])]),
  (21, [((0, 2), .target 12 [0, 1, 2, 3, 4, 5, 6]), ((0, 3), .blocked [1, 2] [0, 4, 5, 6]), ((0, 5), .target 12 [0, 1, 5, 6, 4, 2, 3]), ((0, 6), .blocked [1, 5] [0, 2, 3, 4]), ((1, 2), .target 14 [1, 0, 2, 3, 4, 5, 6]), ((1, 3), .blocked [0, 2] [1, 4, 5, 6]), ((1, 4), .blocked [2, 5] [0, 1, 3, 6]), ((1, 5), .target 14 [1, 0, 5, 6, 4, 2, 3]), ((1, 6), .blocked [0, 5] [1, 2, 3, 4]), ((2, 3), .blocked [0, 1] [2, 4, 5, 6]), ((2, 4), .blocked [0, 1] [2, 3]), ((4, 5), .blocked [0, 1] [2, 3, 4]), ((5, 6), .blocked [0, 1] [2, 3, 4, 5])]),
  (22, [((0, 1), .target 12 [0, 1, 2, 3, 4, 5, 6]), ((0, 3), .blocked [1, 2] [0, 4, 5, 6]), ((0, 5), .target 16 [0, 1, 2, 3, 4, 5, 6]), ((0, 6), .blocked [1, 5] [0, 2, 3, 4]), ((1, 2), .blocked [3, 4] [0, 1, 5, 6]), ((1, 3), .blocked [0, 2] [1, 4, 5, 6]), ((1, 4), .blocked [2, 5] [0, 1, 3, 6]), ((1, 5), .target 12 [5, 1, 2, 4, 3, 0, 6]), ((1, 6), .blocked [0, 5] [1, 2, 3, 4]), ((2, 3), .blocked [0, 1] [2, 4, 5, 6]), ((2, 4), .blocked [0, 1] [2, 3]), ((4, 5), .blocked [0, 1] [2, 3, 4]), ((5, 6), .blocked [0, 1] [2, 3, 4, 5])]),
  (23, [((0, 1), .target 13 [0, 1, 2, 3, 4, 5, 6]), ((0, 3), .blocked [1, 2] [0, 4, 5, 6]), ((0, 4), .target 16 [0, 1, 2, 3, 4, 5, 6]), ((0, 6), .blocked [1, 4] [0, 2, 3]), ((1, 2), .blocked [3, 4] [0, 1, 5, 6]), ((1, 3), .blocked [0, 2] [1, 4, 5, 6]), ((1, 4), .target 13 [4, 1, 3, 2, 0, 6, 5]), ((1, 5), .blocked [4, 6] [0, 1, 2, 3]), ((1, 6), .blocked [0, 5] [1, 2, 3, 4]), ((2, 3), .blocked [0, 1] [2, 4, 5, 6]), ((2, 4), .blocked [0, 1] [2, 3]), ((4, 5), .blocked [0, 1] [2, 3, 4]), ((5, 6), .blocked [0, 1] [2, 3, 4, 5])])
]

theorem rows5_checked : ∀ row ∈ rows5, movesCheck Maps.get 2907 (Maps.get row.1) row.2 = true := by
  decide +kernel

def rows6 : List (Nat × List CodeMove) := [
  (24, [((0, 1), .target 14 [0, 1, 2, 3, 4, 5, 6]), ((0, 3), .blocked [1, 2] [0, 4, 5, 6]), ((0, 4), .blocked [2, 5] [0, 1, 3, 6]), ((0, 5), .target 13 [4, 1, 3, 2, 0, 6, 5]), ((0, 6), .blocked [1, 5] [0, 2, 3, 4]), ((1, 2), .blocked [3, 4] [0, 1, 5, 6]), ((1, 3), .blocked [0, 2] [1, 4, 5, 6]), ((1, 5), .target 12 [1, 5, 0, 6, 3, 2, 4]), ((1, 6), .blocked [0, 5] [1, 2, 3, 4]), ((2, 3), .blocked [0, 1] [2, 4, 5, 6]), ((2, 4), .blocked [0, 1] [2, 3]), ((4, 5), .blocked [0, 1] [2, 3, 4]), ((5, 6), .blocked [0, 1] [2, 3, 4, 5])]),
  (25, [((0, 1), .target 15 [0, 1, 2, 3, 4, 5, 6]), ((0, 3), .blocked [1, 2] [0, 4, 5, 6]), ((0, 4), .target 12 [5, 1, 2, 4, 3, 0, 6]), ((0, 5), .blocked [4, 6] [0, 1, 2, 3]), ((0, 6), .blocked [1, 5] [0, 2, 3, 4]), ((1, 2), .blocked [3, 4] [0, 1, 5, 6]), ((1, 3), .blocked [0, 2] [1, 4, 5, 6]), ((1, 4), .target 12 [1, 5, 0, 6, 3, 2, 4]), ((1, 6), .blocked [0, 4] [1, 2, 3]), ((2, 3), .blocked [0, 1] [2, 4, 5, 6]), ((2, 4), .blocked [0, 1] [2, 3]), ((4, 5), .blocked [0, 1] [2, 3, 4]), ((5, 6), .blocked [0, 1] [2, 3, 4, 5])]),
  (26, [((0, 4), .blocked [5, 6] [0]), ((0, 5), .blocked [4, 6] [0]), ((0, 6), .blocked [4, 5] [0]), ((1, 2), .blocked [3, 4] [0, 1, 5, 6]), ((1, 3), .blocked [2, 6] [0, 1, 4, 5]), ((1, 4), .target 17 [0, 1, 2, 3, 4, 5, 6]), ((1, 5), .blocked [4, 6] [0, 5]), ((1, 6), .target 17 [0, 1, 3, 2, 6, 5, 4]), ((2, 3), .blocked [1, 4] [0, 3, 5, 6]), ((2, 4), .blocked [1, 3] [0, 4, 5, 6]), ((3, 6), .blocked [1, 2] [0, 4, 5, 6]), ((4, 5), .target 12 [0, 1, 2, 4, 3, 6, 5]), ((5, 6), .target 12 [0, 1, 4, 2, 5, 6, 3])]),
  (27, [((0, 3), .blocked [4, 6] [0]), ((0, 4), .blocked [3, 6] [0]), ((0, 6), .blocked [3, 4] [0]), ((1, 2), .blocked [3, 4] [0, 1, 5, 6]), ((1, 3), .target 14 [3, 5, 4, 2, 0, 6, 1]), ((1, 4), .target 18 [0, 1, 2, 3, 4, 5, 6]), ((1, 5), .blocked [4, 6] [0, 1, 2, 3]), ((1, 6), .target 14 [3, 5, 6, 1, 0, 4, 2]), ((2, 3), .blocked [1, 4] [0, 3, 5, 6]), ((2, 4), .blocked [1, 3] [0, 4, 5, 6]), ((3, 6), .target 13 [0, 1, 2, 3, 4, 5, 6]), ((4, 5), .blocked [1, 6] [0, 2, 3, 4]), ((5, 6), .blocked [1, 4] [0, 2, 3, 6])])
]

theorem rows6_checked : ∀ row ∈ rows6, movesCheck Maps.get 2907 (Maps.get row.1) row.2 = true := by
  decide +kernel

def rows7 : List (Nat × List CodeMove) := [
  (28, [((0, 3), .blocked [2, 6] [0, 1, 4, 5]), ((0, 4), .target 17 [0, 1, 2, 4, 3, 6, 5]), ((0, 5), .target 14 [3, 5, 4, 2, 0, 6, 1]), ((0, 6), .target 18 [0, 1, 2, 4, 3, 6, 5]), ((1, 2), .blocked [3, 4] [0, 1, 5, 6]), ((1, 4), .target 18 [1, 0, 4, 5, 2, 3, 6]), ((1, 5), .target 14 [5, 3, 2, 4, 1, 6, 0]), ((1, 6), .target 17 [1, 0, 4, 2, 5, 6, 3]), ((2, 3), .blocked [0, 6] [1, 2, 4, 5]), ((2, 4), .blocked [1, 3] [0, 4, 5, 6]), ((3, 6), .blocked [0, 2] [1, 4, 5, 6]), ((4, 5), .target 14 [0, 1, 2, 4, 3, 6, 5]), ((5, 6), .target 14 [1, 0, 4, 2, 5, 6, 3])]),
  (29, [((0, 3), .blocked [4, 6] [0, 5]), ((0, 4), .target 17 [0, 1, 3, 6, 2, 4, 5]), ((0, 5), .blocked [4, 6] [0, 1, 2, 3]), ((0, 6), .target 14 [3, 5, 6, 0, 1, 2, 4]), ((1, 2), .blocked [3, 4] [0, 1, 5, 6]), ((1, 3), .target 14 [5, 3, 2, 4, 1, 6, 0]), ((1, 4), .target 17 [1, 0, 4, 5, 2, 3, 6]), ((1, 6), .blocked [3, 4] [0, 5, 6]), ((2, 3), .blocked [1, 4] [0, 3, 5, 6]), ((2, 4), .blocked [1, 3] [0, 4, 5, 6]), ((3, 6), .target 15 [0, 1, 2, 3, 4, 5, 6]), ((4, 5), .blocked [0, 6] [1, 2, 3, 4]), ((5, 6), .blocked [0, 4] [1, 2, 3, 6])]),
  (30, [((0, 3), .blocked [1, 4] [0, 5, 6]), ((0, 5), .blocked [3, 6] [0]), ((0, 6), .blocked [1, 5] [0, 2, 3, 4]), ((1, 2), .blocked [3, 4] [0, 1, 5, 6]), ((1, 3), .target 17 [2, 6, 0, 4, 5, 1, 3]), ((1, 4), .target 15 [3, 4, 5, 0, 6, 1, 2]), ((1, 5), .target 19 [0, 1, 2, 3, 4, 5, 6]), ((1, 6), .blocked [0, 5] [1, 2, 3, 4]), ((2, 3), .blocked [1, 4] [0, 3, 5, 6]), ((2, 4), .blocked [1, 3] [0, 4, 5, 6]), ((3, 4), .target 12 [0, 1, 2, 3, 4, 5, 6]), ((4, 5), .blocked [0, 1] [2, 3, 4]), ((5, 6), .blocked [0, 1] [2, 3, 4, 5])]),
  (31, [((0, 2), .target 20 [0, 1, 2, 3, 4, 5, 6]), ((0, 3), .blocked [1, 2] [0, 4, 5, 6]), ((0, 4), .target 21 [0, 1, 2, 3, 4, 5, 6]), ((0, 5), .target 20 [0, 1, 5, 6, 4, 2, 3]), ((0, 6), .blocked [1, 5] [0, 2, 3, 4]), ((1, 2), .target 20 [1, 0, 2, 3, 4, 5, 6]), ((1, 3), .blocked [0, 2] [1, 4, 5, 6]), ((1, 4), .target 21 [1, 0, 2, 3, 4, 5, 6]), ((1, 5), .target 20 [1, 0, 5, 6, 4, 2, 3]), ((1, 6), .blocked [0, 5] [1, 2, 3, 4]), ((2, 3), .blocked [0, 1] [2, 4, 5, 6]), ((2, 4), .blocked [0, 1] [2, 3]), ((4, 5), .blocked [0, 1] [2, 3, 4]), ((5, 6), .blocked [0, 1] [2, 3, 4, 5])])
]

theorem rows7_checked : ∀ row ∈ rows7, movesCheck Maps.get 2907 (Maps.get row.1) row.2 = true := by
  decide +kernel

def rows : List (Nat × List CodeMove) :=
  rows0 ++ (
  rows1 ++ (
  rows2 ++ (
  rows3 ++ (
  rows4 ++ (
  rows5 ++ (
  rows6 ++ (
  rows7)))))))

theorem rows_checked : ∀ row ∈ rows, movesCheck Maps.get 2907 (Maps.get row.1) row.2 = true := by
  unfold rows
  refine List.forall_mem_append.mpr ⟨rows0_checked, ?_⟩
  refine List.forall_mem_append.mpr ⟨rows1_checked, ?_⟩
  refine List.forall_mem_append.mpr ⟨rows2_checked, ?_⟩
  refine List.forall_mem_append.mpr ⟨rows3_checked, ?_⟩
  refine List.forall_mem_append.mpr ⟨rows4_checked, ?_⟩
  refine List.forall_mem_append.mpr ⟨rows5_checked, ?_⟩
  refine List.forall_mem_append.mpr ⟨rows6_checked, ?_⟩
  exact rows7_checked

end Ununfoldability.Vertex.Minima.CellCensusData.Moves.Part00
