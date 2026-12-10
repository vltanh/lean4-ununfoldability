module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree6.Witnesses

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree6

open TriangulationSearch

def search_6 : TriangulationSearch.Complex := insert {6, 1, 2} (fan 6)

def search_6_4 : TriangulationSearch.Complex := insert {4, 2, 3} (search_6)

def search_6_4_5 : TriangulationSearch.Complex := insert {5, 2, 4} (search_6_4)

theorem search_6_4_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_6_4_5) = true := by
  decide +kernel

def search_6_4_6 : TriangulationSearch.Complex := insert {6, 2, 4} (search_6_4)

theorem search_6_4_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_6_4_6) = true := by
  decide +kernel

def search_6_4_7 : TriangulationSearch.Complex := insert {7, 2, 4} (search_6_4)

def search_6_4_7_7 : TriangulationSearch.Complex := insert {7, 2, 6} (search_6_4_7)

def search_6_4_7_7_1 : TriangulationSearch.Complex := insert {1, 4, 5} (search_6_4_7_7)

theorem search_6_4_7_7_1_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_4_7_7_1) = true := by
  decide +kernel

def search_6_4_7_7_6 : TriangulationSearch.Complex := insert {6, 4, 5} (search_6_4_7_7)

theorem search_6_4_7_7_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_4_7_7_6) = true := by
  decide +kernel

def search_6_4_7_7_7 : TriangulationSearch.Complex := insert {7, 4, 5} (search_6_4_7_7)

def search_6_4_7_7_7_3 : TriangulationSearch.Complex := insert {3, 5, 6} (search_6_4_7_7_7)

theorem search_6_4_7_7_7_3_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_4_7_7_7_3) = true := by
  decide +kernel

def search_6_4_7_7_7_7 : TriangulationSearch.Complex := insert {7, 5, 6} (search_6_4_7_7_7)

theorem search_6_4_7_7_7_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_4_7_7_7_7) = true := by
  decide +kernel

def search_6_4_7_7_7_8 : TriangulationSearch.Complex := insert {8, 5, 6} (search_6_4_7_7_7)

theorem search_6_4_7_7_7_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_4_7_7_7_8) = true := by
  decide +kernel

theorem search_6_4_7_7_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_4_7_7_7) = true := by
  refine check_succ_of_children (edge := (5, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_7_7_7) {0, 5, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_7_7_7) {1, 5, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_7_7_7) {2, 5, 6}) h).elim
  · exact fun _ => search_6_4_7_7_7_3_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_7_7_7) {4, 5, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_7_7_7) {5, 5, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_7_7_7) {6, 5, 6}) h).elim
  · exact fun _ => search_6_4_7_7_7_7_checked
  · exact fun _ => search_6_4_7_7_7_8_checked

def search_6_4_7_7_8 : TriangulationSearch.Complex := insert {8, 4, 5} (search_6_4_7_7)

theorem search_6_4_7_7_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_4_7_7_8) = true := by
  decide +kernel

theorem search_6_4_7_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_6_4_7_7) = true := by
  refine check_succ_of_children (edge := (4, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_7_7) {0, 4, 5}) h).elim
  · exact fun _ => search_6_4_7_7_1_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_7_7) {2, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_7_7) {3, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_7_7) {4, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_7_7) {5, 4, 5}) h).elim
  · exact fun _ => search_6_4_7_7_6_checked
  · exact fun _ => search_6_4_7_7_7_checked
  · exact fun _ => search_6_4_7_7_8_checked

theorem search_6_4_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_6_4_7) = true := by
  refine check_succ_of_children (edge := (2, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_7) {0, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_7) {1, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_7) {2, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_7) {3, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_7) {4, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_7) {5, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_7) {6, 2, 6}) h).elim
  · exact fun _ => search_6_4_7_7_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_7) {8, 2, 6}) h).elim

def search_6_4_8 : TriangulationSearch.Complex := insert {8, 2, 4} (search_6_4)

def search_6_4_8_8 : TriangulationSearch.Complex := insert {8, 2, 6} (search_6_4_8)

def search_6_4_8_8_1 : TriangulationSearch.Complex := insert {1, 4, 5} (search_6_4_8_8)

theorem search_6_4_8_8_1_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_4_8_8_1) = true := by
  decide +kernel

def search_6_4_8_8_6 : TriangulationSearch.Complex := insert {6, 4, 5} (search_6_4_8_8)

theorem search_6_4_8_8_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_4_8_8_6) = true := by
  decide +kernel

def search_6_4_8_8_7 : TriangulationSearch.Complex := insert {7, 4, 5} (search_6_4_8_8)

theorem search_6_4_8_8_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_4_8_8_7) = true := by
  decide +kernel

def search_6_4_8_8_8 : TriangulationSearch.Complex := insert {8, 4, 5} (search_6_4_8_8)

def search_6_4_8_8_8_3 : TriangulationSearch.Complex := insert {3, 5, 6} (search_6_4_8_8_8)

theorem search_6_4_8_8_8_3_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_4_8_8_8_3) = true := by
  decide +kernel

def search_6_4_8_8_8_7 : TriangulationSearch.Complex := insert {7, 5, 6} (search_6_4_8_8_8)

theorem search_6_4_8_8_8_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_4_8_8_8_7) = true := by
  decide +kernel

def search_6_4_8_8_8_8 : TriangulationSearch.Complex := insert {8, 5, 6} (search_6_4_8_8_8)

theorem search_6_4_8_8_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_4_8_8_8_8) = true := by
  decide +kernel

theorem search_6_4_8_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_4_8_8_8) = true := by
  refine check_succ_of_children (edge := (5, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_8_8_8) {0, 5, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_8_8_8) {1, 5, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_8_8_8) {2, 5, 6}) h).elim
  · exact fun _ => search_6_4_8_8_8_3_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_8_8_8) {4, 5, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_8_8_8) {5, 5, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_8_8_8) {6, 5, 6}) h).elim
  · exact fun _ => search_6_4_8_8_8_7_checked
  · exact fun _ => search_6_4_8_8_8_8_checked

theorem search_6_4_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_6_4_8_8) = true := by
  refine check_succ_of_children (edge := (4, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_8_8) {0, 4, 5}) h).elim
  · exact fun _ => search_6_4_8_8_1_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_8_8) {2, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_8_8) {3, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_8_8) {4, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_8_8) {5, 4, 5}) h).elim
  · exact fun _ => search_6_4_8_8_6_checked
  · exact fun _ => search_6_4_8_8_7_checked
  · exact fun _ => search_6_4_8_8_8_checked

theorem search_6_4_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_6_4_8) = true := by
  refine check_succ_of_children (edge := (2, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_8) {0, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_8) {1, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_8) {2, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_8) {3, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_8) {4, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_8) {5, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_8) {6, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4_8) {7, 2, 6}) h).elim
  · exact fun _ => search_6_4_8_8_checked

theorem search_6_4_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      12 (search_6_4) = true := by
  refine check_succ_of_children (edge := (2, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4) {0, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4) {1, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4) {2, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4) {3, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_4) {4, 2, 4}) h).elim
  · exact fun _ => search_6_4_5_checked
  · exact fun _ => search_6_4_6_checked
  · exact fun _ => search_6_4_7_checked
  · exact fun _ => search_6_4_8_checked

def search_6_5 : TriangulationSearch.Complex := insert {5, 2, 3} (search_6)

def search_6_5_4 : TriangulationSearch.Complex := insert {4, 2, 5} (search_6_5)

def search_6_5_4_6 : TriangulationSearch.Complex := insert {6, 2, 4} (search_6_5_4)

def search_6_5_4_6_1 : TriangulationSearch.Complex := insert {1, 3, 4} (search_6_5_4_6)

theorem search_6_5_4_6_1_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_5_4_6_1) = true := by
  decide +kernel

def search_6_5_4_6_6 : TriangulationSearch.Complex := insert {6, 3, 4} (search_6_5_4_6)

theorem search_6_5_4_6_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_5_4_6_6) = true := by
  decide +kernel

def search_6_5_4_6_7 : TriangulationSearch.Complex := insert {7, 3, 4} (search_6_5_4_6)

theorem search_6_5_4_6_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_5_4_6_7) = true := by
  decide +kernel

def search_6_5_4_6_8 : TriangulationSearch.Complex := insert {8, 3, 4} (search_6_5_4_6)

theorem search_6_5_4_6_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_5_4_6_8) = true := by
  decide +kernel

theorem search_6_5_4_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_6_5_4_6) = true := by
  refine check_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_4_6) {0, 3, 4}) h).elim
  · exact fun _ => search_6_5_4_6_1_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_4_6) {2, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_4_6) {3, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_4_6) {4, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_4_6) {5, 3, 4}) h).elim
  · exact fun _ => search_6_5_4_6_6_checked
  · exact fun _ => search_6_5_4_6_7_checked
  · exact fun _ => search_6_5_4_6_8_checked

theorem search_6_5_4_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_6_5_4) = true := by
  refine check_succ_of_children (edge := (2, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_4) {0, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_4) {1, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_4) {2, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_4) {3, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_4) {4, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_4) {5, 2, 4}) h).elim
  · exact fun _ => search_6_5_4_6_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_4) {7, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_4) {8, 2, 4}) h).elim

def search_6_5_6 : TriangulationSearch.Complex := insert {6, 2, 5} (search_6_5)

def search_6_5_6_1 : TriangulationSearch.Complex := insert {1, 3, 4} (search_6_5_6)

theorem search_6_5_6_1_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_6_5_6_1) = true := by
  decide +kernel

def search_6_5_6_5 : TriangulationSearch.Complex := insert {5, 3, 4} (search_6_5_6)

theorem search_6_5_6_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_6_5_6_5) = true := by
  decide +kernel

def search_6_5_6_6 : TriangulationSearch.Complex := insert {6, 3, 4} (search_6_5_6)

theorem search_6_5_6_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_6_5_6_6) = true := by
  decide +kernel

def search_6_5_6_7 : TriangulationSearch.Complex := insert {7, 3, 4} (search_6_5_6)

theorem search_6_5_6_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_6_5_6_7) = true := by
  decide +kernel

def search_6_5_6_8 : TriangulationSearch.Complex := insert {8, 3, 4} (search_6_5_6)

theorem search_6_5_6_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_6_5_6_8) = true := by
  decide +kernel

theorem search_6_5_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_6_5_6) = true := by
  refine check_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_6) {0, 3, 4}) h).elim
  · exact fun _ => search_6_5_6_1_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_6) {2, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_6) {3, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_6) {4, 3, 4}) h).elim
  · exact fun _ => search_6_5_6_5_checked
  · exact fun _ => search_6_5_6_6_checked
  · exact fun _ => search_6_5_6_7_checked
  · exact fun _ => search_6_5_6_8_checked

def search_6_5_7 : TriangulationSearch.Complex := insert {7, 2, 5} (search_6_5)

def search_6_5_7_7 : TriangulationSearch.Complex := insert {7, 2, 6} (search_6_5_7)

def search_6_5_7_7_1 : TriangulationSearch.Complex := insert {1, 3, 4} (search_6_5_7_7)

theorem search_6_5_7_7_1_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_5_7_7_1) = true := by
  decide +kernel

def search_6_5_7_7_5 : TriangulationSearch.Complex := insert {5, 3, 4} (search_6_5_7_7)

theorem search_6_5_7_7_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_5_7_7_5) = true := by
  decide +kernel

def search_6_5_7_7_7 : TriangulationSearch.Complex := insert {7, 3, 4} (search_6_5_7_7)

theorem search_6_5_7_7_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_5_7_7_7) = true := by
  decide +kernel

def search_6_5_7_7_8 : TriangulationSearch.Complex := insert {8, 3, 4} (search_6_5_7_7)

theorem search_6_5_7_7_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_5_7_7_8) = true := by
  decide +kernel

theorem search_6_5_7_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_6_5_7_7) = true := by
  refine check_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_7_7) {0, 3, 4}) h).elim
  · exact fun _ => search_6_5_7_7_1_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_7_7) {2, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_7_7) {3, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_7_7) {4, 3, 4}) h).elim
  · exact fun _ => search_6_5_7_7_5_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_7_7) {6, 3, 4}) h).elim
  · exact fun _ => search_6_5_7_7_7_checked
  · exact fun _ => search_6_5_7_7_8_checked

theorem search_6_5_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_6_5_7) = true := by
  refine check_succ_of_children (edge := (2, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_7) {0, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_7) {1, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_7) {2, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_7) {3, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_7) {4, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_7) {5, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_7) {6, 2, 6}) h).elim
  · exact fun _ => search_6_5_7_7_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_7) {8, 2, 6}) h).elim

def search_6_5_8 : TriangulationSearch.Complex := insert {8, 2, 5} (search_6_5)

def search_6_5_8_8 : TriangulationSearch.Complex := insert {8, 2, 6} (search_6_5_8)

def search_6_5_8_8_1 : TriangulationSearch.Complex := insert {1, 3, 4} (search_6_5_8_8)

theorem search_6_5_8_8_1_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_5_8_8_1) = true := by
  decide +kernel

def search_6_5_8_8_5 : TriangulationSearch.Complex := insert {5, 3, 4} (search_6_5_8_8)

theorem search_6_5_8_8_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_5_8_8_5) = true := by
  decide +kernel

def search_6_5_8_8_7 : TriangulationSearch.Complex := insert {7, 3, 4} (search_6_5_8_8)

theorem search_6_5_8_8_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_5_8_8_7) = true := by
  decide +kernel

def search_6_5_8_8_8 : TriangulationSearch.Complex := insert {8, 3, 4} (search_6_5_8_8)

theorem search_6_5_8_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_5_8_8_8) = true := by
  decide +kernel

theorem search_6_5_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_6_5_8_8) = true := by
  refine check_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_8_8) {0, 3, 4}) h).elim
  · exact fun _ => search_6_5_8_8_1_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_8_8) {2, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_8_8) {3, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_8_8) {4, 3, 4}) h).elim
  · exact fun _ => search_6_5_8_8_5_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_8_8) {6, 3, 4}) h).elim
  · exact fun _ => search_6_5_8_8_7_checked
  · exact fun _ => search_6_5_8_8_8_checked

theorem search_6_5_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_6_5_8) = true := by
  refine check_succ_of_children (edge := (2, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_8) {0, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_8) {1, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_8) {2, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_8) {3, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_8) {4, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_8) {5, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_8) {6, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5_8) {7, 2, 6}) h).elim
  · exact fun _ => search_6_5_8_8_checked

theorem search_6_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      12 (search_6_5) = true := by
  refine check_succ_of_children (edge := (2, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5) {0, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5) {1, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5) {2, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5) {3, 2, 5}) h).elim
  · exact fun _ => search_6_5_4_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_5) {5, 2, 5}) h).elim
  · exact fun _ => search_6_5_6_checked
  · exact fun _ => search_6_5_7_checked
  · exact fun _ => search_6_5_8_checked

def search_6_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_6)

def search_6_6_1 : TriangulationSearch.Complex := insert {1, 3, 4} (search_6_6)

def search_6_6_1_5 : TriangulationSearch.Complex := insert {5, 1, 3} (search_6_6_1)

theorem search_6_6_1_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_6_6_1_5) = true := by
  decide +kernel

def search_6_6_1_7 : TriangulationSearch.Complex := insert {7, 1, 3} (search_6_6_1)

theorem search_6_6_1_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_6_6_1_7) = true := by
  decide +kernel

def search_6_6_1_8 : TriangulationSearch.Complex := insert {8, 1, 3} (search_6_6_1)

theorem search_6_6_1_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_6_6_1_8) = true := by
  decide +kernel

theorem search_6_6_1_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_6_6_1) = true := by
  refine check_succ_of_children (edge := (1, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_1) {0, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_1) {1, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_1) {2, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_1) {3, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_1) {4, 1, 3}) h).elim
  · exact fun _ => search_6_6_1_5_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_1) {6, 1, 3}) h).elim
  · exact fun _ => search_6_6_1_7_checked
  · exact fun _ => search_6_6_1_8_checked

def search_6_6_5 : TriangulationSearch.Complex := insert {5, 3, 4} (search_6_6)

theorem search_6_6_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_6_6_5) = true := by
  decide +kernel

def search_6_6_6 : TriangulationSearch.Complex := insert {6, 3, 4} (search_6_6)

theorem search_6_6_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_6_6_6) = true := by
  decide +kernel

def search_6_6_7 : TriangulationSearch.Complex := insert {7, 3, 4} (search_6_6)

def search_6_6_7_5 : TriangulationSearch.Complex := insert {5, 3, 6} (search_6_6_7)

def search_6_6_7_5_7 : TriangulationSearch.Complex := insert {7, 3, 5} (search_6_6_7_5)

def search_6_6_7_5_7_1 : TriangulationSearch.Complex := insert {1, 4, 5} (search_6_6_7_5_7)

theorem search_6_6_7_5_7_1_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_6_7_5_7_1) = true := by
  decide +kernel

def search_6_6_7_5_7_2 : TriangulationSearch.Complex := insert {2, 4, 5} (search_6_6_7_5_7)

theorem search_6_6_7_5_7_2_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_6_7_5_7_2) = true := by
  decide +kernel

def search_6_6_7_5_7_7 : TriangulationSearch.Complex := insert {7, 4, 5} (search_6_6_7_5_7)

theorem search_6_6_7_5_7_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_6_7_5_7_7) = true := by
  decide +kernel

def search_6_6_7_5_7_8 : TriangulationSearch.Complex := insert {8, 4, 5} (search_6_6_7_5_7)

theorem search_6_6_7_5_7_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_6_7_5_7_8) = true := by
  decide +kernel

theorem search_6_6_7_5_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_6_7_5_7) = true := by
  refine check_succ_of_children (edge := (4, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7_5_7) {0, 4, 5}) h).elim
  · exact fun _ => search_6_6_7_5_7_1_checked
  · exact fun _ => search_6_6_7_5_7_2_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7_5_7) {3, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7_5_7) {4, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7_5_7) {5, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7_5_7) {6, 4, 5}) h).elim
  · exact fun _ => search_6_6_7_5_7_7_checked
  · exact fun _ => search_6_6_7_5_7_8_checked

theorem search_6_6_7_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_6_6_7_5) = true := by
  refine check_succ_of_children (edge := (3, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7_5) {0, 3, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7_5) {1, 3, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7_5) {2, 3, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7_5) {3, 3, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7_5) {4, 3, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7_5) {5, 3, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7_5) {6, 3, 5}) h).elim
  · exact fun _ => search_6_6_7_5_7_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7_5) {8, 3, 5}) h).elim

def search_6_6_7_7 : TriangulationSearch.Complex := insert {7, 3, 6} (search_6_6_7)

def search_6_6_7_7_1 : TriangulationSearch.Complex := insert {1, 4, 5} (search_6_6_7_7)

theorem search_6_6_7_7_1_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_6_7_7_1) = true := by
  decide +kernel

def search_6_6_7_7_2 : TriangulationSearch.Complex := insert {2, 4, 5} (search_6_6_7_7)

theorem search_6_6_7_7_2_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_6_7_7_2) = true := by
  decide +kernel

def search_6_6_7_7_7 : TriangulationSearch.Complex := insert {7, 4, 5} (search_6_6_7_7)

theorem search_6_6_7_7_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_6_7_7_7) = true := by
  decide +kernel

def search_6_6_7_7_8 : TriangulationSearch.Complex := insert {8, 4, 5} (search_6_6_7_7)

theorem search_6_6_7_7_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_6_7_7_8) = true := by
  decide +kernel

theorem search_6_6_7_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_6_6_7_7) = true := by
  refine check_succ_of_children (edge := (4, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7_7) {0, 4, 5}) h).elim
  · exact fun _ => search_6_6_7_7_1_checked
  · exact fun _ => search_6_6_7_7_2_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7_7) {3, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7_7) {4, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7_7) {5, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7_7) {6, 4, 5}) h).elim
  · exact fun _ => search_6_6_7_7_7_checked
  · exact fun _ => search_6_6_7_7_8_checked

def search_6_6_7_8 : TriangulationSearch.Complex := insert {8, 3, 6} (search_6_6_7)

def search_6_6_7_8_8 : TriangulationSearch.Complex := insert {8, 3, 7} (search_6_6_7_8)

def search_6_6_7_8_8_1 : TriangulationSearch.Complex := insert {1, 4, 5} (search_6_6_7_8_8)

theorem search_6_6_7_8_8_1_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_6_7_8_8_1) = true := by
  decide +kernel

def search_6_6_7_8_8_2 : TriangulationSearch.Complex := insert {2, 4, 5} (search_6_6_7_8_8)

theorem search_6_6_7_8_8_2_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_6_7_8_8_2) = true := by
  decide +kernel

def search_6_6_7_8_8_7 : TriangulationSearch.Complex := insert {7, 4, 5} (search_6_6_7_8_8)

theorem search_6_6_7_8_8_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_6_7_8_8_7) = true := by
  decide +kernel

def search_6_6_7_8_8_8 : TriangulationSearch.Complex := insert {8, 4, 5} (search_6_6_7_8_8)

theorem search_6_6_7_8_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_6_7_8_8_8) = true := by
  decide +kernel

theorem search_6_6_7_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_6_7_8_8) = true := by
  refine check_succ_of_children (edge := (4, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7_8_8) {0, 4, 5}) h).elim
  · exact fun _ => search_6_6_7_8_8_1_checked
  · exact fun _ => search_6_6_7_8_8_2_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7_8_8) {3, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7_8_8) {4, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7_8_8) {5, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7_8_8) {6, 4, 5}) h).elim
  · exact fun _ => search_6_6_7_8_8_7_checked
  · exact fun _ => search_6_6_7_8_8_8_checked

theorem search_6_6_7_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_6_6_7_8) = true := by
  refine check_succ_of_children (edge := (3, 7)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7_8) {0, 3, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7_8) {1, 3, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7_8) {2, 3, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7_8) {3, 3, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7_8) {4, 3, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7_8) {5, 3, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7_8) {6, 3, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7_8) {7, 3, 7}) h).elim
  · exact fun _ => search_6_6_7_8_8_checked

theorem search_6_6_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_6_6_7) = true := by
  refine check_succ_of_children (edge := (3, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7) {0, 3, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7) {1, 3, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7) {2, 3, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7) {3, 3, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7) {4, 3, 6}) h).elim
  · exact fun _ => search_6_6_7_5_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_7) {6, 3, 6}) h).elim
  · exact fun _ => search_6_6_7_7_checked
  · exact fun _ => search_6_6_7_8_checked

def search_6_6_8 : TriangulationSearch.Complex := insert {8, 3, 4} (search_6_6)

def search_6_6_8_5 : TriangulationSearch.Complex := insert {5, 3, 6} (search_6_6_8)

def search_6_6_8_5_8 : TriangulationSearch.Complex := insert {8, 3, 5} (search_6_6_8_5)

def search_6_6_8_5_8_1 : TriangulationSearch.Complex := insert {1, 4, 5} (search_6_6_8_5_8)

theorem search_6_6_8_5_8_1_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_6_8_5_8_1) = true := by
  decide +kernel

def search_6_6_8_5_8_2 : TriangulationSearch.Complex := insert {2, 4, 5} (search_6_6_8_5_8)

theorem search_6_6_8_5_8_2_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_6_8_5_8_2) = true := by
  decide +kernel

def search_6_6_8_5_8_7 : TriangulationSearch.Complex := insert {7, 4, 5} (search_6_6_8_5_8)

theorem search_6_6_8_5_8_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_6_8_5_8_7) = true := by
  decide +kernel

def search_6_6_8_5_8_8 : TriangulationSearch.Complex := insert {8, 4, 5} (search_6_6_8_5_8)

theorem search_6_6_8_5_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_6_8_5_8_8) = true := by
  decide +kernel

theorem search_6_6_8_5_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_6_8_5_8) = true := by
  refine check_succ_of_children (edge := (4, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8_5_8) {0, 4, 5}) h).elim
  · exact fun _ => search_6_6_8_5_8_1_checked
  · exact fun _ => search_6_6_8_5_8_2_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8_5_8) {3, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8_5_8) {4, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8_5_8) {5, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8_5_8) {6, 4, 5}) h).elim
  · exact fun _ => search_6_6_8_5_8_7_checked
  · exact fun _ => search_6_6_8_5_8_8_checked

theorem search_6_6_8_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_6_6_8_5) = true := by
  refine check_succ_of_children (edge := (3, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8_5) {0, 3, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8_5) {1, 3, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8_5) {2, 3, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8_5) {3, 3, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8_5) {4, 3, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8_5) {5, 3, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8_5) {6, 3, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8_5) {7, 3, 5}) h).elim
  · exact fun _ => search_6_6_8_5_8_checked

def search_6_6_8_7 : TriangulationSearch.Complex := insert {7, 3, 6} (search_6_6_8)

def search_6_6_8_7_8 : TriangulationSearch.Complex := insert {8, 3, 7} (search_6_6_8_7)

def search_6_6_8_7_8_1 : TriangulationSearch.Complex := insert {1, 4, 5} (search_6_6_8_7_8)

theorem search_6_6_8_7_8_1_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_6_8_7_8_1) = true := by
  decide +kernel

def search_6_6_8_7_8_2 : TriangulationSearch.Complex := insert {2, 4, 5} (search_6_6_8_7_8)

theorem search_6_6_8_7_8_2_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_6_8_7_8_2) = true := by
  decide +kernel

def search_6_6_8_7_8_7 : TriangulationSearch.Complex := insert {7, 4, 5} (search_6_6_8_7_8)

theorem search_6_6_8_7_8_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_6_8_7_8_7) = true := by
  decide +kernel

def search_6_6_8_7_8_8 : TriangulationSearch.Complex := insert {8, 4, 5} (search_6_6_8_7_8)

theorem search_6_6_8_7_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_6_8_7_8_8) = true := by
  decide +kernel

theorem search_6_6_8_7_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_6_8_7_8) = true := by
  refine check_succ_of_children (edge := (4, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8_7_8) {0, 4, 5}) h).elim
  · exact fun _ => search_6_6_8_7_8_1_checked
  · exact fun _ => search_6_6_8_7_8_2_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8_7_8) {3, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8_7_8) {4, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8_7_8) {5, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8_7_8) {6, 4, 5}) h).elim
  · exact fun _ => search_6_6_8_7_8_7_checked
  · exact fun _ => search_6_6_8_7_8_8_checked

theorem search_6_6_8_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_6_6_8_7) = true := by
  refine check_succ_of_children (edge := (3, 7)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8_7) {0, 3, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8_7) {1, 3, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8_7) {2, 3, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8_7) {3, 3, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8_7) {4, 3, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8_7) {5, 3, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8_7) {6, 3, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8_7) {7, 3, 7}) h).elim
  · exact fun _ => search_6_6_8_7_8_checked

def search_6_6_8_8 : TriangulationSearch.Complex := insert {8, 3, 6} (search_6_6_8)

def search_6_6_8_8_1 : TriangulationSearch.Complex := insert {1, 4, 5} (search_6_6_8_8)

theorem search_6_6_8_8_1_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_6_8_8_1) = true := by
  decide +kernel

def search_6_6_8_8_2 : TriangulationSearch.Complex := insert {2, 4, 5} (search_6_6_8_8)

theorem search_6_6_8_8_2_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_6_8_8_2) = true := by
  decide +kernel

def search_6_6_8_8_7 : TriangulationSearch.Complex := insert {7, 4, 5} (search_6_6_8_8)

theorem search_6_6_8_8_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_6_8_8_7) = true := by
  decide +kernel

def search_6_6_8_8_8 : TriangulationSearch.Complex := insert {8, 4, 5} (search_6_6_8_8)

theorem search_6_6_8_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_6_8_8_8) = true := by
  decide +kernel

theorem search_6_6_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_6_6_8_8) = true := by
  refine check_succ_of_children (edge := (4, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8_8) {0, 4, 5}) h).elim
  · exact fun _ => search_6_6_8_8_1_checked
  · exact fun _ => search_6_6_8_8_2_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8_8) {3, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8_8) {4, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8_8) {5, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8_8) {6, 4, 5}) h).elim
  · exact fun _ => search_6_6_8_8_7_checked
  · exact fun _ => search_6_6_8_8_8_checked

theorem search_6_6_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_6_6_8) = true := by
  refine check_succ_of_children (edge := (3, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8) {0, 3, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8) {1, 3, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8) {2, 3, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8) {3, 3, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8) {4, 3, 6}) h).elim
  · exact fun _ => search_6_6_8_5_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6_8) {6, 3, 6}) h).elim
  · exact fun _ => search_6_6_8_7_checked
  · exact fun _ => search_6_6_8_8_checked

theorem search_6_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      12 (search_6_6) = true := by
  refine check_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6) {0, 3, 4}) h).elim
  · exact fun _ => search_6_6_1_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6) {2, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6) {3, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_6) {4, 3, 4}) h).elim
  · exact fun _ => search_6_6_5_checked
  · exact fun _ => search_6_6_6_checked
  · exact fun _ => search_6_6_7_checked
  · exact fun _ => search_6_6_8_checked

def search_6_7 : TriangulationSearch.Complex := insert {7, 2, 3} (search_6)

def search_6_7_4 : TriangulationSearch.Complex := insert {4, 2, 6} (search_6_7)

def search_6_7_4_7 : TriangulationSearch.Complex := insert {7, 2, 4} (search_6_7_4)

def search_6_7_4_7_5 : TriangulationSearch.Complex := insert {5, 3, 4} (search_6_7_4_7)

theorem search_6_7_4_7_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_7_4_7_5) = true := by
  decide +kernel

def search_6_7_4_7_6 : TriangulationSearch.Complex := insert {6, 3, 4} (search_6_7_4_7)

theorem search_6_7_4_7_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_7_4_7_6) = true := by
  decide +kernel

def search_6_7_4_7_7 : TriangulationSearch.Complex := insert {7, 3, 4} (search_6_7_4_7)

theorem search_6_7_4_7_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_7_4_7_7) = true := by
  decide +kernel

theorem search_6_7_4_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_6_7_4_7) = true := by
  refine check_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_4_7) {0, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_4_7) {1, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_4_7) {2, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_4_7) {3, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_4_7) {4, 3, 4}) h).elim
  · exact fun _ => search_6_7_4_7_5_checked
  · exact fun _ => search_6_7_4_7_6_checked
  · exact fun _ => search_6_7_4_7_7_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_4_7) {8, 3, 4}) h).elim

theorem search_6_7_4_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_6_7_4) = true := by
  refine check_succ_of_children (edge := (2, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_4) {0, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_4) {1, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_4) {2, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_4) {3, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_4) {4, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_4) {5, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_4) {6, 2, 4}) h).elim
  · exact fun _ => search_6_7_4_7_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_4) {8, 2, 4}) h).elim

def search_6_7_5 : TriangulationSearch.Complex := insert {5, 2, 6} (search_6_7)

def search_6_7_5_7 : TriangulationSearch.Complex := insert {7, 2, 5} (search_6_7_5)

def search_6_7_5_7_1 : TriangulationSearch.Complex := insert {1, 3, 4} (search_6_7_5_7)

theorem search_6_7_5_7_1_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_7_5_7_1) = true := by
  decide +kernel

def search_6_7_5_7_5 : TriangulationSearch.Complex := insert {5, 3, 4} (search_6_7_5_7)

theorem search_6_7_5_7_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_7_5_7_5) = true := by
  decide +kernel

def search_6_7_5_7_6 : TriangulationSearch.Complex := insert {6, 3, 4} (search_6_7_5_7)

theorem search_6_7_5_7_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_7_5_7_6) = true := by
  decide +kernel

def search_6_7_5_7_7 : TriangulationSearch.Complex := insert {7, 3, 4} (search_6_7_5_7)

theorem search_6_7_5_7_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_7_5_7_7) = true := by
  decide +kernel

def search_6_7_5_7_8 : TriangulationSearch.Complex := insert {8, 3, 4} (search_6_7_5_7)

def search_6_7_5_7_8_1 : TriangulationSearch.Complex := insert {1, 3, 7} (search_6_7_5_7_8)

theorem search_6_7_5_7_8_1_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_7_5_7_8_1) = true := by
  decide +kernel

def search_6_7_5_7_8_5 : TriangulationSearch.Complex := insert {5, 3, 7} (search_6_7_5_7_8)

theorem search_6_7_5_7_8_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_7_5_7_8_5) = true := by
  decide +kernel

def search_6_7_5_7_8_6 : TriangulationSearch.Complex := insert {6, 3, 7} (search_6_7_5_7_8)

theorem search_6_7_5_7_8_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_7_5_7_8_6) = true := by
  decide +kernel

def search_6_7_5_7_8_8 : TriangulationSearch.Complex := insert {8, 3, 7} (search_6_7_5_7_8)

theorem search_6_7_5_7_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_7_5_7_8_8) = true := by
  decide +kernel

theorem search_6_7_5_7_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_7_5_7_8) = true := by
  refine check_succ_of_children (edge := (3, 7)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_5_7_8) {0, 3, 7}) h).elim
  · exact fun _ => search_6_7_5_7_8_1_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_5_7_8) {2, 3, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_5_7_8) {3, 3, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_5_7_8) {4, 3, 7}) h).elim
  · exact fun _ => search_6_7_5_7_8_5_checked
  · exact fun _ => search_6_7_5_7_8_6_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_5_7_8) {7, 3, 7}) h).elim
  · exact fun _ => search_6_7_5_7_8_8_checked

theorem search_6_7_5_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_6_7_5_7) = true := by
  refine check_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_5_7) {0, 3, 4}) h).elim
  · exact fun _ => search_6_7_5_7_1_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_5_7) {2, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_5_7) {3, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_5_7) {4, 3, 4}) h).elim
  · exact fun _ => search_6_7_5_7_5_checked
  · exact fun _ => search_6_7_5_7_6_checked
  · exact fun _ => search_6_7_5_7_7_checked
  · exact fun _ => search_6_7_5_7_8_checked

theorem search_6_7_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_6_7_5) = true := by
  refine check_succ_of_children (edge := (2, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_5) {0, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_5) {1, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_5) {2, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_5) {3, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_5) {4, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_5) {5, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_5) {6, 2, 5}) h).elim
  · exact fun _ => search_6_7_5_7_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_5) {8, 2, 5}) h).elim

def search_6_7_7 : TriangulationSearch.Complex := insert {7, 2, 6} (search_6_7)

def search_6_7_7_1 : TriangulationSearch.Complex := insert {1, 3, 4} (search_6_7_7)

def search_6_7_7_1_5 : TriangulationSearch.Complex := insert {5, 1, 3} (search_6_7_7_1)

theorem search_6_7_7_1_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_7_7_1_5) = true := by
  decide +kernel

def search_6_7_7_1_7 : TriangulationSearch.Complex := insert {7, 1, 3} (search_6_7_7_1)

theorem search_6_7_7_1_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_7_7_1_7) = true := by
  decide +kernel

def search_6_7_7_1_8 : TriangulationSearch.Complex := insert {8, 1, 3} (search_6_7_7_1)

theorem search_6_7_7_1_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_7_7_1_8) = true := by
  decide +kernel

theorem search_6_7_7_1_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_6_7_7_1) = true := by
  refine check_succ_of_children (edge := (1, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_7_1) {0, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_7_1) {1, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_7_1) {2, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_7_1) {3, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_7_1) {4, 1, 3}) h).elim
  · exact fun _ => search_6_7_7_1_5_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_7_1) {6, 1, 3}) h).elim
  · exact fun _ => search_6_7_7_1_7_checked
  · exact fun _ => search_6_7_7_1_8_checked

def search_6_7_7_5 : TriangulationSearch.Complex := insert {5, 3, 4} (search_6_7_7)

def search_6_7_7_5_1 : TriangulationSearch.Complex := insert {1, 3, 5} (search_6_7_7_5)

theorem search_6_7_7_5_1_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_7_7_5_1) = true := by
  decide +kernel

def search_6_7_7_5_6 : TriangulationSearch.Complex := insert {6, 3, 5} (search_6_7_7_5)

theorem search_6_7_7_5_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_7_7_5_6) = true := by
  decide +kernel

def search_6_7_7_5_7 : TriangulationSearch.Complex := insert {7, 3, 5} (search_6_7_7_5)

theorem search_6_7_7_5_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_7_7_5_7) = true := by
  decide +kernel

def search_6_7_7_5_8 : TriangulationSearch.Complex := insert {8, 3, 5} (search_6_7_7_5)

theorem search_6_7_7_5_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_7_7_5_8) = true := by
  decide +kernel

theorem search_6_7_7_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_6_7_7_5) = true := by
  refine check_succ_of_children (edge := (3, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_7_5) {0, 3, 5}) h).elim
  · exact fun _ => search_6_7_7_5_1_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_7_5) {2, 3, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_7_5) {3, 3, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_7_5) {4, 3, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_7_5) {5, 3, 5}) h).elim
  · exact fun _ => search_6_7_7_5_6_checked
  · exact fun _ => search_6_7_7_5_7_checked
  · exact fun _ => search_6_7_7_5_8_checked

def search_6_7_7_7 : TriangulationSearch.Complex := insert {7, 3, 4} (search_6_7_7)

def search_6_7_7_7_1 : TriangulationSearch.Complex := insert {1, 4, 5} (search_6_7_7_7)

theorem search_6_7_7_7_1_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_7_7_7_1) = true := by
  decide +kernel

def search_6_7_7_7_6 : TriangulationSearch.Complex := insert {6, 4, 5} (search_6_7_7_7)

theorem search_6_7_7_7_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_7_7_7_6) = true := by
  decide +kernel

def search_6_7_7_7_7 : TriangulationSearch.Complex := insert {7, 4, 5} (search_6_7_7_7)

theorem search_6_7_7_7_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_7_7_7_7) = true := by
  decide +kernel

def search_6_7_7_7_8 : TriangulationSearch.Complex := insert {8, 4, 5} (search_6_7_7_7)

theorem search_6_7_7_7_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_7_7_7_8) = true := by
  decide +kernel

theorem search_6_7_7_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_6_7_7_7) = true := by
  refine check_succ_of_children (edge := (4, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_7_7) {0, 4, 5}) h).elim
  · exact fun _ => search_6_7_7_7_1_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_7_7) {2, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_7_7) {3, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_7_7) {4, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_7_7) {5, 4, 5}) h).elim
  · exact fun _ => search_6_7_7_7_6_checked
  · exact fun _ => search_6_7_7_7_7_checked
  · exact fun _ => search_6_7_7_7_8_checked

def search_6_7_7_8 : TriangulationSearch.Complex := insert {8, 3, 4} (search_6_7_7)

def search_6_7_7_8_1 : TriangulationSearch.Complex := insert {1, 3, 7} (search_6_7_7_8)

theorem search_6_7_7_8_1_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_7_7_8_1) = true := by
  decide +kernel

def search_6_7_7_8_5 : TriangulationSearch.Complex := insert {5, 3, 7} (search_6_7_7_8)

theorem search_6_7_7_8_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_7_7_8_5) = true := by
  decide +kernel

def search_6_7_7_8_6 : TriangulationSearch.Complex := insert {6, 3, 7} (search_6_7_7_8)

theorem search_6_7_7_8_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_7_7_8_6) = true := by
  decide +kernel

def search_6_7_7_8_8 : TriangulationSearch.Complex := insert {8, 3, 7} (search_6_7_7_8)

def search_6_7_7_8_8_1 : TriangulationSearch.Complex := insert {1, 4, 5} (search_6_7_7_8_8)

theorem search_6_7_7_8_8_1_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_7_7_8_8_1) = true := by
  decide +kernel

def search_6_7_7_8_8_6 : TriangulationSearch.Complex := insert {6, 4, 5} (search_6_7_7_8_8)

theorem search_6_7_7_8_8_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_7_7_8_8_6) = true := by
  decide +kernel

def search_6_7_7_8_8_7 : TriangulationSearch.Complex := insert {7, 4, 5} (search_6_7_7_8_8)

theorem search_6_7_7_8_8_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_7_7_8_8_7) = true := by
  decide +kernel

def search_6_7_7_8_8_8 : TriangulationSearch.Complex := insert {8, 4, 5} (search_6_7_7_8_8)

theorem search_6_7_7_8_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_7_7_8_8_8) = true := by
  decide +kernel

theorem search_6_7_7_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_7_7_8_8) = true := by
  refine check_succ_of_children (edge := (4, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_7_8_8) {0, 4, 5}) h).elim
  · exact fun _ => search_6_7_7_8_8_1_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_7_8_8) {2, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_7_8_8) {3, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_7_8_8) {4, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_7_8_8) {5, 4, 5}) h).elim
  · exact fun _ => search_6_7_7_8_8_6_checked
  · exact fun _ => search_6_7_7_8_8_7_checked
  · exact fun _ => search_6_7_7_8_8_8_checked

theorem search_6_7_7_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_6_7_7_8) = true := by
  refine check_succ_of_children (edge := (3, 7)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_7_8) {0, 3, 7}) h).elim
  · exact fun _ => search_6_7_7_8_1_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_7_8) {2, 3, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_7_8) {3, 3, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_7_8) {4, 3, 7}) h).elim
  · exact fun _ => search_6_7_7_8_5_checked
  · exact fun _ => search_6_7_7_8_6_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_7_8) {7, 3, 7}) h).elim
  · exact fun _ => search_6_7_7_8_8_checked

theorem search_6_7_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_6_7_7) = true := by
  refine check_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_7) {0, 3, 4}) h).elim
  · exact fun _ => search_6_7_7_1_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_7) {2, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_7) {3, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_7) {4, 3, 4}) h).elim
  · exact fun _ => search_6_7_7_5_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_7) {6, 3, 4}) h).elim
  · exact fun _ => search_6_7_7_7_checked
  · exact fun _ => search_6_7_7_8_checked

def search_6_7_8 : TriangulationSearch.Complex := insert {8, 2, 6} (search_6_7)

def search_6_7_8_8 : TriangulationSearch.Complex := insert {8, 2, 7} (search_6_7_8)

def search_6_7_8_8_1 : TriangulationSearch.Complex := insert {1, 3, 4} (search_6_7_8_8)

theorem search_6_7_8_8_1_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_7_8_8_1) = true := by
  decide +kernel

def search_6_7_8_8_5 : TriangulationSearch.Complex := insert {5, 3, 4} (search_6_7_8_8)

def search_6_7_8_8_5_1 : TriangulationSearch.Complex := insert {1, 3, 5} (search_6_7_8_8_5)

theorem search_6_7_8_8_5_1_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_7_8_8_5_1) = true := by
  decide +kernel

def search_6_7_8_8_5_6 : TriangulationSearch.Complex := insert {6, 3, 5} (search_6_7_8_8_5)

theorem search_6_7_8_8_5_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_7_8_8_5_6) = true := by
  decide +kernel

def search_6_7_8_8_5_7 : TriangulationSearch.Complex := insert {7, 3, 5} (search_6_7_8_8_5)

theorem search_6_7_8_8_5_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_7_8_8_5_7) = true := by
  decide +kernel

def search_6_7_8_8_5_8 : TriangulationSearch.Complex := insert {8, 3, 5} (search_6_7_8_8_5)

theorem search_6_7_8_8_5_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_7_8_8_5_8) = true := by
  decide +kernel

theorem search_6_7_8_8_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_7_8_8_5) = true := by
  refine check_succ_of_children (edge := (3, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_8_8_5) {0, 3, 5}) h).elim
  · exact fun _ => search_6_7_8_8_5_1_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_8_8_5) {2, 3, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_8_8_5) {3, 3, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_8_8_5) {4, 3, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_8_8_5) {5, 3, 5}) h).elim
  · exact fun _ => search_6_7_8_8_5_6_checked
  · exact fun _ => search_6_7_8_8_5_7_checked
  · exact fun _ => search_6_7_8_8_5_8_checked

def search_6_7_8_8_7 : TriangulationSearch.Complex := insert {7, 3, 4} (search_6_7_8_8)

def search_6_7_8_8_7_1 : TriangulationSearch.Complex := insert {1, 4, 5} (search_6_7_8_8_7)

theorem search_6_7_8_8_7_1_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_7_8_8_7_1) = true := by
  decide +kernel

def search_6_7_8_8_7_6 : TriangulationSearch.Complex := insert {6, 4, 5} (search_6_7_8_8_7)

theorem search_6_7_8_8_7_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_7_8_8_7_6) = true := by
  decide +kernel

def search_6_7_8_8_7_7 : TriangulationSearch.Complex := insert {7, 4, 5} (search_6_7_8_8_7)

theorem search_6_7_8_8_7_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_7_8_8_7_7) = true := by
  decide +kernel

def search_6_7_8_8_7_8 : TriangulationSearch.Complex := insert {8, 4, 5} (search_6_7_8_8_7)

theorem search_6_7_8_8_7_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_7_8_8_7_8) = true := by
  decide +kernel

theorem search_6_7_8_8_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_7_8_8_7) = true := by
  refine check_succ_of_children (edge := (4, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_8_8_7) {0, 4, 5}) h).elim
  · exact fun _ => search_6_7_8_8_7_1_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_8_8_7) {2, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_8_8_7) {3, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_8_8_7) {4, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_8_8_7) {5, 4, 5}) h).elim
  · exact fun _ => search_6_7_8_8_7_6_checked
  · exact fun _ => search_6_7_8_8_7_7_checked
  · exact fun _ => search_6_7_8_8_7_8_checked

def search_6_7_8_8_8 : TriangulationSearch.Complex := insert {8, 3, 4} (search_6_7_8_8)

def search_6_7_8_8_8_1 : TriangulationSearch.Complex := insert {1, 3, 7} (search_6_7_8_8_8)

theorem search_6_7_8_8_8_1_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_7_8_8_8_1) = true := by
  decide +kernel

def search_6_7_8_8_8_5 : TriangulationSearch.Complex := insert {5, 3, 7} (search_6_7_8_8_8)

theorem search_6_7_8_8_8_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_7_8_8_8_5) = true := by
  decide +kernel

def search_6_7_8_8_8_8 : TriangulationSearch.Complex := insert {8, 3, 7} (search_6_7_8_8_8)

theorem search_6_7_8_8_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_7_8_8_8_8) = true := by
  decide +kernel

theorem search_6_7_8_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_7_8_8_8) = true := by
  refine check_succ_of_children (edge := (3, 7)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_8_8_8) {0, 3, 7}) h).elim
  · exact fun _ => search_6_7_8_8_8_1_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_8_8_8) {2, 3, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_8_8_8) {3, 3, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_8_8_8) {4, 3, 7}) h).elim
  · exact fun _ => search_6_7_8_8_8_5_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_8_8_8) {6, 3, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_8_8_8) {7, 3, 7}) h).elim
  · exact fun _ => search_6_7_8_8_8_8_checked

theorem search_6_7_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_6_7_8_8) = true := by
  refine check_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_8_8) {0, 3, 4}) h).elim
  · exact fun _ => search_6_7_8_8_1_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_8_8) {2, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_8_8) {3, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_8_8) {4, 3, 4}) h).elim
  · exact fun _ => search_6_7_8_8_5_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_8_8) {6, 3, 4}) h).elim
  · exact fun _ => search_6_7_8_8_7_checked
  · exact fun _ => search_6_7_8_8_8_checked

theorem search_6_7_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_6_7_8) = true := by
  refine check_succ_of_children (edge := (2, 7)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_8) {0, 2, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_8) {1, 2, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_8) {2, 2, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_8) {3, 2, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_8) {4, 2, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_8) {5, 2, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_8) {6, 2, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7_8) {7, 2, 7}) h).elim
  · exact fun _ => search_6_7_8_8_checked

theorem search_6_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      12 (search_6_7) = true := by
  refine check_succ_of_children (edge := (2, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7) {0, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7) {1, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7) {2, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7) {3, 2, 6}) h).elim
  · exact fun _ => search_6_7_4_checked
  · exact fun _ => search_6_7_5_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_7) {6, 2, 6}) h).elim
  · exact fun _ => search_6_7_7_checked
  · exact fun _ => search_6_7_8_checked

def search_6_8 : TriangulationSearch.Complex := insert {8, 2, 3} (search_6)

def search_6_8_4 : TriangulationSearch.Complex := insert {4, 2, 6} (search_6_8)

def search_6_8_4_8 : TriangulationSearch.Complex := insert {8, 2, 4} (search_6_8_4)

def search_6_8_4_8_5 : TriangulationSearch.Complex := insert {5, 3, 4} (search_6_8_4_8)

theorem search_6_8_4_8_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_8_4_8_5) = true := by
  decide +kernel

def search_6_8_4_8_6 : TriangulationSearch.Complex := insert {6, 3, 4} (search_6_8_4_8)

theorem search_6_8_4_8_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_8_4_8_6) = true := by
  decide +kernel

def search_6_8_4_8_8 : TriangulationSearch.Complex := insert {8, 3, 4} (search_6_8_4_8)

theorem search_6_8_4_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_8_4_8_8) = true := by
  decide +kernel

theorem search_6_8_4_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_6_8_4_8) = true := by
  refine check_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_4_8) {0, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_4_8) {1, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_4_8) {2, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_4_8) {3, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_4_8) {4, 3, 4}) h).elim
  · exact fun _ => search_6_8_4_8_5_checked
  · exact fun _ => search_6_8_4_8_6_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_4_8) {7, 3, 4}) h).elim
  · exact fun _ => search_6_8_4_8_8_checked

theorem search_6_8_4_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_6_8_4) = true := by
  refine check_succ_of_children (edge := (2, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_4) {0, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_4) {1, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_4) {2, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_4) {3, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_4) {4, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_4) {5, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_4) {6, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_4) {7, 2, 4}) h).elim
  · exact fun _ => search_6_8_4_8_checked

def search_6_8_5 : TriangulationSearch.Complex := insert {5, 2, 6} (search_6_8)

def search_6_8_5_8 : TriangulationSearch.Complex := insert {8, 2, 5} (search_6_8_5)

def search_6_8_5_8_1 : TriangulationSearch.Complex := insert {1, 3, 4} (search_6_8_5_8)

theorem search_6_8_5_8_1_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_8_5_8_1) = true := by
  decide +kernel

def search_6_8_5_8_5 : TriangulationSearch.Complex := insert {5, 3, 4} (search_6_8_5_8)

theorem search_6_8_5_8_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_8_5_8_5) = true := by
  decide +kernel

def search_6_8_5_8_6 : TriangulationSearch.Complex := insert {6, 3, 4} (search_6_8_5_8)

theorem search_6_8_5_8_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_8_5_8_6) = true := by
  decide +kernel

def search_6_8_5_8_7 : TriangulationSearch.Complex := insert {7, 3, 4} (search_6_8_5_8)

def search_6_8_5_8_7_1 : TriangulationSearch.Complex := insert {1, 3, 7} (search_6_8_5_8_7)

theorem search_6_8_5_8_7_1_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_8_5_8_7_1) = true := by
  decide +kernel

def search_6_8_5_8_7_6 : TriangulationSearch.Complex := insert {6, 3, 7} (search_6_8_5_8_7)

theorem search_6_8_5_8_7_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_8_5_8_7_6) = true := by
  decide +kernel

def search_6_8_5_8_7_8 : TriangulationSearch.Complex := insert {8, 3, 7} (search_6_8_5_8_7)

theorem search_6_8_5_8_7_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_8_5_8_7_8) = true := by
  decide +kernel

theorem search_6_8_5_8_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_8_5_8_7) = true := by
  refine check_succ_of_children (edge := (3, 7)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_5_8_7) {0, 3, 7}) h).elim
  · exact fun _ => search_6_8_5_8_7_1_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_5_8_7) {2, 3, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_5_8_7) {3, 3, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_5_8_7) {4, 3, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_5_8_7) {5, 3, 7}) h).elim
  · exact fun _ => search_6_8_5_8_7_6_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_5_8_7) {7, 3, 7}) h).elim
  · exact fun _ => search_6_8_5_8_7_8_checked

def search_6_8_5_8_8 : TriangulationSearch.Complex := insert {8, 3, 4} (search_6_8_5_8)

theorem search_6_8_5_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_8_5_8_8) = true := by
  decide +kernel

theorem search_6_8_5_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_6_8_5_8) = true := by
  refine check_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_5_8) {0, 3, 4}) h).elim
  · exact fun _ => search_6_8_5_8_1_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_5_8) {2, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_5_8) {3, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_5_8) {4, 3, 4}) h).elim
  · exact fun _ => search_6_8_5_8_5_checked
  · exact fun _ => search_6_8_5_8_6_checked
  · exact fun _ => search_6_8_5_8_7_checked
  · exact fun _ => search_6_8_5_8_8_checked

theorem search_6_8_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_6_8_5) = true := by
  refine check_succ_of_children (edge := (2, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_5) {0, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_5) {1, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_5) {2, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_5) {3, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_5) {4, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_5) {5, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_5) {6, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_5) {7, 2, 5}) h).elim
  · exact fun _ => search_6_8_5_8_checked

def search_6_8_7 : TriangulationSearch.Complex := insert {7, 2, 6} (search_6_8)

def search_6_8_7_8 : TriangulationSearch.Complex := insert {8, 2, 7} (search_6_8_7)

def search_6_8_7_8_1 : TriangulationSearch.Complex := insert {1, 3, 4} (search_6_8_7_8)

theorem search_6_8_7_8_1_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_8_7_8_1) = true := by
  decide +kernel

def search_6_8_7_8_5 : TriangulationSearch.Complex := insert {5, 3, 4} (search_6_8_7_8)

def search_6_8_7_8_5_1 : TriangulationSearch.Complex := insert {1, 3, 5} (search_6_8_7_8_5)

theorem search_6_8_7_8_5_1_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_8_7_8_5_1) = true := by
  decide +kernel

def search_6_8_7_8_5_6 : TriangulationSearch.Complex := insert {6, 3, 5} (search_6_8_7_8_5)

theorem search_6_8_7_8_5_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_8_7_8_5_6) = true := by
  decide +kernel

def search_6_8_7_8_5_7 : TriangulationSearch.Complex := insert {7, 3, 5} (search_6_8_7_8_5)

theorem search_6_8_7_8_5_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_8_7_8_5_7) = true := by
  decide +kernel

def search_6_8_7_8_5_8 : TriangulationSearch.Complex := insert {8, 3, 5} (search_6_8_7_8_5)

theorem search_6_8_7_8_5_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_8_7_8_5_8) = true := by
  decide +kernel

theorem search_6_8_7_8_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_8_7_8_5) = true := by
  refine check_succ_of_children (edge := (3, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_7_8_5) {0, 3, 5}) h).elim
  · exact fun _ => search_6_8_7_8_5_1_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_7_8_5) {2, 3, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_7_8_5) {3, 3, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_7_8_5) {4, 3, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_7_8_5) {5, 3, 5}) h).elim
  · exact fun _ => search_6_8_7_8_5_6_checked
  · exact fun _ => search_6_8_7_8_5_7_checked
  · exact fun _ => search_6_8_7_8_5_8_checked

def search_6_8_7_8_7 : TriangulationSearch.Complex := insert {7, 3, 4} (search_6_8_7_8)

def search_6_8_7_8_7_1 : TriangulationSearch.Complex := insert {1, 3, 7} (search_6_8_7_8_7)

theorem search_6_8_7_8_7_1_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_8_7_8_7_1) = true := by
  decide +kernel

def search_6_8_7_8_7_5 : TriangulationSearch.Complex := insert {5, 3, 7} (search_6_8_7_8_7)

theorem search_6_8_7_8_7_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_8_7_8_7_5) = true := by
  decide +kernel

def search_6_8_7_8_7_6 : TriangulationSearch.Complex := insert {6, 3, 7} (search_6_8_7_8_7)

theorem search_6_8_7_8_7_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_8_7_8_7_6) = true := by
  decide +kernel

def search_6_8_7_8_7_8 : TriangulationSearch.Complex := insert {8, 3, 7} (search_6_8_7_8_7)

theorem search_6_8_7_8_7_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_8_7_8_7_8) = true := by
  decide +kernel

theorem search_6_8_7_8_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_8_7_8_7) = true := by
  refine check_succ_of_children (edge := (3, 7)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_7_8_7) {0, 3, 7}) h).elim
  · exact fun _ => search_6_8_7_8_7_1_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_7_8_7) {2, 3, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_7_8_7) {3, 3, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_7_8_7) {4, 3, 7}) h).elim
  · exact fun _ => search_6_8_7_8_7_5_checked
  · exact fun _ => search_6_8_7_8_7_6_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_7_8_7) {7, 3, 7}) h).elim
  · exact fun _ => search_6_8_7_8_7_8_checked

def search_6_8_7_8_8 : TriangulationSearch.Complex := insert {8, 3, 4} (search_6_8_7_8)

def search_6_8_7_8_8_1 : TriangulationSearch.Complex := insert {1, 4, 5} (search_6_8_7_8_8)

theorem search_6_8_7_8_8_1_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_8_7_8_8_1) = true := by
  decide +kernel

def search_6_8_7_8_8_6 : TriangulationSearch.Complex := insert {6, 4, 5} (search_6_8_7_8_8)

theorem search_6_8_7_8_8_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_8_7_8_8_6) = true := by
  decide +kernel

def search_6_8_7_8_8_7 : TriangulationSearch.Complex := insert {7, 4, 5} (search_6_8_7_8_8)

theorem search_6_8_7_8_8_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_8_7_8_8_7) = true := by
  decide +kernel

def search_6_8_7_8_8_8 : TriangulationSearch.Complex := insert {8, 4, 5} (search_6_8_7_8_8)

theorem search_6_8_7_8_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_8_7_8_8_8) = true := by
  decide +kernel

theorem search_6_8_7_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_8_7_8_8) = true := by
  refine check_succ_of_children (edge := (4, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_7_8_8) {0, 4, 5}) h).elim
  · exact fun _ => search_6_8_7_8_8_1_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_7_8_8) {2, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_7_8_8) {3, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_7_8_8) {4, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_7_8_8) {5, 4, 5}) h).elim
  · exact fun _ => search_6_8_7_8_8_6_checked
  · exact fun _ => search_6_8_7_8_8_7_checked
  · exact fun _ => search_6_8_7_8_8_8_checked

theorem search_6_8_7_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_6_8_7_8) = true := by
  refine check_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_7_8) {0, 3, 4}) h).elim
  · exact fun _ => search_6_8_7_8_1_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_7_8) {2, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_7_8) {3, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_7_8) {4, 3, 4}) h).elim
  · exact fun _ => search_6_8_7_8_5_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_7_8) {6, 3, 4}) h).elim
  · exact fun _ => search_6_8_7_8_7_checked
  · exact fun _ => search_6_8_7_8_8_checked

theorem search_6_8_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_6_8_7) = true := by
  refine check_succ_of_children (edge := (2, 7)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_7) {0, 2, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_7) {1, 2, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_7) {2, 2, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_7) {3, 2, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_7) {4, 2, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_7) {5, 2, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_7) {6, 2, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_7) {7, 2, 7}) h).elim
  · exact fun _ => search_6_8_7_8_checked

def search_6_8_8 : TriangulationSearch.Complex := insert {8, 2, 6} (search_6_8)

def search_6_8_8_1 : TriangulationSearch.Complex := insert {1, 3, 4} (search_6_8_8)

def search_6_8_8_1_5 : TriangulationSearch.Complex := insert {5, 1, 3} (search_6_8_8_1)

theorem search_6_8_8_1_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_8_8_1_5) = true := by
  decide +kernel

def search_6_8_8_1_7 : TriangulationSearch.Complex := insert {7, 1, 3} (search_6_8_8_1)

theorem search_6_8_8_1_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_8_8_1_7) = true := by
  decide +kernel

def search_6_8_8_1_8 : TriangulationSearch.Complex := insert {8, 1, 3} (search_6_8_8_1)

theorem search_6_8_8_1_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_8_8_1_8) = true := by
  decide +kernel

theorem search_6_8_8_1_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_6_8_8_1) = true := by
  refine check_succ_of_children (edge := (1, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_8_1) {0, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_8_1) {1, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_8_1) {2, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_8_1) {3, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_8_1) {4, 1, 3}) h).elim
  · exact fun _ => search_6_8_8_1_5_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_8_1) {6, 1, 3}) h).elim
  · exact fun _ => search_6_8_8_1_7_checked
  · exact fun _ => search_6_8_8_1_8_checked

def search_6_8_8_5 : TriangulationSearch.Complex := insert {5, 3, 4} (search_6_8_8)

def search_6_8_8_5_1 : TriangulationSearch.Complex := insert {1, 3, 5} (search_6_8_8_5)

theorem search_6_8_8_5_1_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_8_8_5_1) = true := by
  decide +kernel

def search_6_8_8_5_6 : TriangulationSearch.Complex := insert {6, 3, 5} (search_6_8_8_5)

theorem search_6_8_8_5_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_8_8_5_6) = true := by
  decide +kernel

def search_6_8_8_5_7 : TriangulationSearch.Complex := insert {7, 3, 5} (search_6_8_8_5)

theorem search_6_8_8_5_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_8_8_5_7) = true := by
  decide +kernel

def search_6_8_8_5_8 : TriangulationSearch.Complex := insert {8, 3, 5} (search_6_8_8_5)

theorem search_6_8_8_5_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_8_8_5_8) = true := by
  decide +kernel

theorem search_6_8_8_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_6_8_8_5) = true := by
  refine check_succ_of_children (edge := (3, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_8_5) {0, 3, 5}) h).elim
  · exact fun _ => search_6_8_8_5_1_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_8_5) {2, 3, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_8_5) {3, 3, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_8_5) {4, 3, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_8_5) {5, 3, 5}) h).elim
  · exact fun _ => search_6_8_8_5_6_checked
  · exact fun _ => search_6_8_8_5_7_checked
  · exact fun _ => search_6_8_8_5_8_checked

def search_6_8_8_7 : TriangulationSearch.Complex := insert {7, 3, 4} (search_6_8_8)

def search_6_8_8_7_1 : TriangulationSearch.Complex := insert {1, 3, 7} (search_6_8_8_7)

theorem search_6_8_8_7_1_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_8_8_7_1) = true := by
  decide +kernel

def search_6_8_8_7_5 : TriangulationSearch.Complex := insert {5, 3, 7} (search_6_8_8_7)

theorem search_6_8_8_7_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_8_8_7_5) = true := by
  decide +kernel

def search_6_8_8_7_8 : TriangulationSearch.Complex := insert {8, 3, 7} (search_6_8_8_7)

def search_6_8_8_7_8_1 : TriangulationSearch.Complex := insert {1, 4, 5} (search_6_8_8_7_8)

theorem search_6_8_8_7_8_1_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_8_8_7_8_1) = true := by
  decide +kernel

def search_6_8_8_7_8_6 : TriangulationSearch.Complex := insert {6, 4, 5} (search_6_8_8_7_8)

theorem search_6_8_8_7_8_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_8_8_7_8_6) = true := by
  decide +kernel

def search_6_8_8_7_8_7 : TriangulationSearch.Complex := insert {7, 4, 5} (search_6_8_8_7_8)

theorem search_6_8_8_7_8_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_8_8_7_8_7) = true := by
  decide +kernel

def search_6_8_8_7_8_8 : TriangulationSearch.Complex := insert {8, 4, 5} (search_6_8_8_7_8)

theorem search_6_8_8_7_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_6_8_8_7_8_8) = true := by
  decide +kernel

theorem search_6_8_8_7_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_8_8_7_8) = true := by
  refine check_succ_of_children (edge := (4, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_8_7_8) {0, 4, 5}) h).elim
  · exact fun _ => search_6_8_8_7_8_1_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_8_7_8) {2, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_8_7_8) {3, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_8_7_8) {4, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_8_7_8) {5, 4, 5}) h).elim
  · exact fun _ => search_6_8_8_7_8_6_checked
  · exact fun _ => search_6_8_8_7_8_7_checked
  · exact fun _ => search_6_8_8_7_8_8_checked

theorem search_6_8_8_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_6_8_8_7) = true := by
  refine check_succ_of_children (edge := (3, 7)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_8_7) {0, 3, 7}) h).elim
  · exact fun _ => search_6_8_8_7_1_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_8_7) {2, 3, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_8_7) {3, 3, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_8_7) {4, 3, 7}) h).elim
  · exact fun _ => search_6_8_8_7_5_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_8_7) {6, 3, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_8_7) {7, 3, 7}) h).elim
  · exact fun _ => search_6_8_8_7_8_checked

def search_6_8_8_8 : TriangulationSearch.Complex := insert {8, 3, 4} (search_6_8_8)

def search_6_8_8_8_1 : TriangulationSearch.Complex := insert {1, 4, 5} (search_6_8_8_8)

theorem search_6_8_8_8_1_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_8_8_8_1) = true := by
  decide +kernel

def search_6_8_8_8_6 : TriangulationSearch.Complex := insert {6, 4, 5} (search_6_8_8_8)

theorem search_6_8_8_8_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_8_8_8_6) = true := by
  decide +kernel

def search_6_8_8_8_7 : TriangulationSearch.Complex := insert {7, 4, 5} (search_6_8_8_8)

theorem search_6_8_8_8_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_8_8_8_7) = true := by
  decide +kernel

def search_6_8_8_8_8 : TriangulationSearch.Complex := insert {8, 4, 5} (search_6_8_8_8)

theorem search_6_8_8_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_6_8_8_8_8) = true := by
  decide +kernel

theorem search_6_8_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_6_8_8_8) = true := by
  refine check_succ_of_children (edge := (4, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_8_8) {0, 4, 5}) h).elim
  · exact fun _ => search_6_8_8_8_1_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_8_8) {2, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_8_8) {3, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_8_8) {4, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_8_8) {5, 4, 5}) h).elim
  · exact fun _ => search_6_8_8_8_6_checked
  · exact fun _ => search_6_8_8_8_7_checked
  · exact fun _ => search_6_8_8_8_8_checked

theorem search_6_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_6_8_8) = true := by
  refine check_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_8) {0, 3, 4}) h).elim
  · exact fun _ => search_6_8_8_1_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_8) {2, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_8) {3, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_8) {4, 3, 4}) h).elim
  · exact fun _ => search_6_8_8_5_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8_8) {6, 3, 4}) h).elim
  · exact fun _ => search_6_8_8_7_checked
  · exact fun _ => search_6_8_8_8_checked

theorem search_6_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      12 (search_6_8) = true := by
  refine check_succ_of_children (edge := (2, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8) {0, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8) {1, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8) {2, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8) {3, 2, 6}) h).elim
  · exact fun _ => search_6_8_4_checked
  · exact fun _ => search_6_8_5_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6_8) {6, 2, 6}) h).elim
  · exact fun _ => search_6_8_7_checked
  · exact fun _ => search_6_8_8_checked

theorem search_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      13 (search_6) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_6) {3, 2, 3}) h).elim
  · exact fun _ => search_6_4_checked
  · exact fun _ => search_6_5_checked
  · exact fun _ => search_6_6_checked
  · exact fun _ => search_6_7_checked
  · exact fun _ => search_6_8_checked

end Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree6
