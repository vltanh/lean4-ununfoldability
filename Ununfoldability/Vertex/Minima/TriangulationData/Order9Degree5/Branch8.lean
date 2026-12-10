module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree5.Witnesses

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree5

open TriangulationSearch

def search_8 : TriangulationSearch.Complex := insert {8, 1, 2} (fan 5)

def search_8_3 : TriangulationSearch.Complex := insert {3, 1, 5} (search_8)

theorem search_8_3_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      12 (search_8_3) = true := by
  decide +kernel

def search_8_4 : TriangulationSearch.Complex := insert {4, 1, 5} (search_8)

def search_8_4_8 : TriangulationSearch.Complex := insert {8, 1, 4} (search_8_4)

theorem search_8_4_8_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      11 (search_8_4_8) = true := by
  decide +kernel

theorem search_8_4_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      12 (search_8_4) = true := by
  refine check_succ_of_children (edge := (1, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_4) {0, 1, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_4) {1, 1, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_4) {2, 1, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_4) {3, 1, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_4) {4, 1, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_4) {5, 1, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_4) {6, 1, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_4) {7, 1, 4}) h).elim
  · exact fun _ => search_8_4_8_checked

def search_8_6 : TriangulationSearch.Complex := insert {6, 1, 5} (search_8)

def search_8_6_8 : TriangulationSearch.Complex := insert {8, 1, 6} (search_8_6)

def search_8_6_8_4 : TriangulationSearch.Complex := insert {4, 2, 3} (search_8_6_8)

theorem search_8_6_8_4_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      10 (search_8_6_8_4) = true := by
  decide +kernel

def search_8_6_8_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_8_6_8)

theorem search_8_6_8_6_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      10 (search_8_6_8_6) = true := by
  decide +kernel

def search_8_6_8_7 : TriangulationSearch.Complex := insert {7, 2, 3} (search_8_6_8)

theorem search_8_6_8_7_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      10 (search_8_6_8_7) = true := by
  decide +kernel

def search_8_6_8_8 : TriangulationSearch.Complex := insert {8, 2, 3} (search_8_6_8)

def search_8_6_8_8_5 : TriangulationSearch.Complex := insert {5, 3, 4} (search_8_6_8_8)

theorem search_8_6_8_8_5_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      9 (search_8_6_8_8_5) = true := by
  decide +kernel

def search_8_6_8_8_6 : TriangulationSearch.Complex := insert {6, 3, 4} (search_8_6_8_8)

theorem search_8_6_8_8_6_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      9 (search_8_6_8_8_6) = true := by
  decide +kernel

def search_8_6_8_8_7 : TriangulationSearch.Complex := insert {7, 3, 4} (search_8_6_8_8)

theorem search_8_6_8_8_7_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      9 (search_8_6_8_8_7) = true := by
  decide +kernel

def search_8_6_8_8_8 : TriangulationSearch.Complex := insert {8, 3, 4} (search_8_6_8_8)

theorem search_8_6_8_8_8_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      9 (search_8_6_8_8_8) = true := by
  decide +kernel

theorem search_8_6_8_8_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      10 (search_8_6_8_8) = true := by
  refine check_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_6_8_8) {0, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_6_8_8) {1, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_6_8_8) {2, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_6_8_8) {3, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_6_8_8) {4, 3, 4}) h).elim
  · exact fun _ => search_8_6_8_8_5_checked
  · exact fun _ => search_8_6_8_8_6_checked
  · exact fun _ => search_8_6_8_8_7_checked
  · exact fun _ => search_8_6_8_8_8_checked

theorem search_8_6_8_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      11 (search_8_6_8) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_6_8) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_6_8) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_6_8) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_6_8) {3, 2, 3}) h).elim
  · exact fun _ => search_8_6_8_4_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_6_8) {5, 2, 3}) h).elim
  · exact fun _ => search_8_6_8_6_checked
  · exact fun _ => search_8_6_8_7_checked
  · exact fun _ => search_8_6_8_8_checked

theorem search_8_6_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      12 (search_8_6) = true := by
  refine check_succ_of_children (edge := (1, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_6) {0, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_6) {1, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_6) {2, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_6) {3, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_6) {4, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_6) {5, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_6) {6, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_6) {7, 1, 6}) h).elim
  · exact fun _ => search_8_6_8_checked

def search_8_7 : TriangulationSearch.Complex := insert {7, 1, 5} (search_8)

def search_8_7_8 : TriangulationSearch.Complex := insert {8, 1, 7} (search_8_7)

def search_8_7_8_4 : TriangulationSearch.Complex := insert {4, 2, 3} (search_8_7_8)

theorem search_8_7_8_4_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      10 (search_8_7_8_4) = true := by
  decide +kernel

def search_8_7_8_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_8_7_8)

theorem search_8_7_8_6_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      10 (search_8_7_8_6) = true := by
  decide +kernel

def search_8_7_8_7 : TriangulationSearch.Complex := insert {7, 2, 3} (search_8_7_8)

theorem search_8_7_8_7_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      10 (search_8_7_8_7) = true := by
  decide +kernel

def search_8_7_8_8 : TriangulationSearch.Complex := insert {8, 2, 3} (search_8_7_8)

def search_8_7_8_8_5 : TriangulationSearch.Complex := insert {5, 3, 4} (search_8_7_8_8)

theorem search_8_7_8_8_5_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      9 (search_8_7_8_8_5) = true := by
  decide +kernel

def search_8_7_8_8_6 : TriangulationSearch.Complex := insert {6, 3, 4} (search_8_7_8_8)

theorem search_8_7_8_8_6_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      9 (search_8_7_8_8_6) = true := by
  decide +kernel

def search_8_7_8_8_7 : TriangulationSearch.Complex := insert {7, 3, 4} (search_8_7_8_8)

theorem search_8_7_8_8_7_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      9 (search_8_7_8_8_7) = true := by
  decide +kernel

def search_8_7_8_8_8 : TriangulationSearch.Complex := insert {8, 3, 4} (search_8_7_8_8)

theorem search_8_7_8_8_8_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      9 (search_8_7_8_8_8) = true := by
  decide +kernel

theorem search_8_7_8_8_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      10 (search_8_7_8_8) = true := by
  refine check_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_7_8_8) {0, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_7_8_8) {1, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_7_8_8) {2, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_7_8_8) {3, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_7_8_8) {4, 3, 4}) h).elim
  · exact fun _ => search_8_7_8_8_5_checked
  · exact fun _ => search_8_7_8_8_6_checked
  · exact fun _ => search_8_7_8_8_7_checked
  · exact fun _ => search_8_7_8_8_8_checked

theorem search_8_7_8_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      11 (search_8_7_8) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_7_8) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_7_8) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_7_8) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_7_8) {3, 2, 3}) h).elim
  · exact fun _ => search_8_7_8_4_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_7_8) {5, 2, 3}) h).elim
  · exact fun _ => search_8_7_8_6_checked
  · exact fun _ => search_8_7_8_7_checked
  · exact fun _ => search_8_7_8_8_checked

theorem search_8_7_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      12 (search_8_7) = true := by
  refine check_succ_of_children (edge := (1, 7)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_7) {0, 1, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_7) {1, 1, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_7) {2, 1, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_7) {3, 1, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_7) {4, 1, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_7) {5, 1, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_7) {6, 1, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_7) {7, 1, 7}) h).elim
  · exact fun _ => search_8_7_8_checked

def search_8_8 : TriangulationSearch.Complex := insert {8, 1, 5} (search_8)

def search_8_8_4 : TriangulationSearch.Complex := insert {4, 2, 3} (search_8_8)

theorem search_8_8_4_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      11 (search_8_8_4) = true := by
  decide +kernel

def search_8_8_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_8_8)

def search_8_8_6_8 : TriangulationSearch.Complex := insert {8, 2, 6} (search_8_8_6)

def search_8_8_6_8_5 : TriangulationSearch.Complex := insert {5, 3, 4} (search_8_8_6_8)

theorem search_8_8_6_8_5_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      9 (search_8_8_6_8_5) = true := by
  decide +kernel

def search_8_8_6_8_6 : TriangulationSearch.Complex := insert {6, 3, 4} (search_8_8_6_8)

theorem search_8_8_6_8_6_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      9 (search_8_8_6_8_6) = true := by
  decide +kernel

def search_8_8_6_8_7 : TriangulationSearch.Complex := insert {7, 3, 4} (search_8_8_6_8)

theorem search_8_8_6_8_7_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      9 (search_8_8_6_8_7) = true := by
  decide +kernel

theorem search_8_8_6_8_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      10 (search_8_8_6_8) = true := by
  refine check_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8_6_8) {0, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8_6_8) {1, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8_6_8) {2, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8_6_8) {3, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8_6_8) {4, 3, 4}) h).elim
  · exact fun _ => search_8_8_6_8_5_checked
  · exact fun _ => search_8_8_6_8_6_checked
  · exact fun _ => search_8_8_6_8_7_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8_6_8) {8, 3, 4}) h).elim

theorem search_8_8_6_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      11 (search_8_8_6) = true := by
  refine check_succ_of_children (edge := (2, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8_6) {0, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8_6) {1, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8_6) {2, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8_6) {3, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8_6) {4, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8_6) {5, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8_6) {6, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8_6) {7, 2, 6}) h).elim
  · exact fun _ => search_8_8_6_8_checked

def search_8_8_7 : TriangulationSearch.Complex := insert {7, 2, 3} (search_8_8)

def search_8_8_7_8 : TriangulationSearch.Complex := insert {8, 2, 7} (search_8_8_7)

def search_8_8_7_8_5 : TriangulationSearch.Complex := insert {5, 3, 4} (search_8_8_7_8)

theorem search_8_8_7_8_5_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      9 (search_8_8_7_8_5) = true := by
  decide +kernel

def search_8_8_7_8_6 : TriangulationSearch.Complex := insert {6, 3, 4} (search_8_8_7_8)

theorem search_8_8_7_8_6_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      9 (search_8_8_7_8_6) = true := by
  decide +kernel

def search_8_8_7_8_7 : TriangulationSearch.Complex := insert {7, 3, 4} (search_8_8_7_8)

theorem search_8_8_7_8_7_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      9 (search_8_8_7_8_7) = true := by
  decide +kernel

theorem search_8_8_7_8_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      10 (search_8_8_7_8) = true := by
  refine check_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8_7_8) {0, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8_7_8) {1, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8_7_8) {2, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8_7_8) {3, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8_7_8) {4, 3, 4}) h).elim
  · exact fun _ => search_8_8_7_8_5_checked
  · exact fun _ => search_8_8_7_8_6_checked
  · exact fun _ => search_8_8_7_8_7_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8_7_8) {8, 3, 4}) h).elim

theorem search_8_8_7_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      11 (search_8_8_7) = true := by
  refine check_succ_of_children (edge := (2, 7)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8_7) {0, 2, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8_7) {1, 2, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8_7) {2, 2, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8_7) {3, 2, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8_7) {4, 2, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8_7) {5, 2, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8_7) {6, 2, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8_7) {7, 2, 7}) h).elim
  · exact fun _ => search_8_8_7_8_checked

def search_8_8_8 : TriangulationSearch.Complex := insert {8, 2, 3} (search_8_8)

def search_8_8_8_5 : TriangulationSearch.Complex := insert {5, 3, 4} (search_8_8_8)

theorem search_8_8_8_5_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      10 (search_8_8_8_5) = true := by
  decide +kernel

def search_8_8_8_6 : TriangulationSearch.Complex := insert {6, 3, 4} (search_8_8_8)

theorem search_8_8_8_6_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      10 (search_8_8_8_6) = true := by
  decide +kernel

def search_8_8_8_7 : TriangulationSearch.Complex := insert {7, 3, 4} (search_8_8_8)

theorem search_8_8_8_7_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      10 (search_8_8_8_7) = true := by
  decide +kernel

def search_8_8_8_8 : TriangulationSearch.Complex := insert {8, 3, 4} (search_8_8_8)

theorem search_8_8_8_8_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      10 (search_8_8_8_8) = true := by
  decide +kernel

theorem search_8_8_8_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      11 (search_8_8_8) = true := by
  refine check_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8_8) {0, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8_8) {1, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8_8) {2, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8_8) {3, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8_8) {4, 3, 4}) h).elim
  · exact fun _ => search_8_8_8_5_checked
  · exact fun _ => search_8_8_8_6_checked
  · exact fun _ => search_8_8_8_7_checked
  · exact fun _ => search_8_8_8_8_checked

theorem search_8_8_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      12 (search_8_8) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8) {3, 2, 3}) h).elim
  · exact fun _ => search_8_8_4_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8_8) {5, 2, 3}) h).elim
  · exact fun _ => search_8_8_6_checked
  · exact fun _ => search_8_8_7_checked
  · exact fun _ => search_8_8_8_checked

theorem search_8_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      13 (search_8) = true := by
  refine check_succ_of_children (edge := (1, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8) {0, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8) {1, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8) {2, 1, 5}) h).elim
  · exact fun _ => search_8_3_checked
  · exact fun _ => search_8_4_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_8) {5, 1, 5}) h).elim
  · exact fun _ => search_8_6_checked
  · exact fun _ => search_8_7_checked
  · exact fun _ => search_8_8_checked

end Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree5
