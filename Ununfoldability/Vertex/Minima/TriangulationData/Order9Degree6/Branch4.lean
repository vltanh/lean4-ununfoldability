module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree6.Witnesses

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree6

open TriangulationSearch

def search_4 : TriangulationSearch.Complex := insert {4, 1, 2} (fan 6)

def search_4_3 : TriangulationSearch.Complex := insert {3, 1, 4} (search_4)

def search_4_3_5 : TriangulationSearch.Complex := insert {5, 1, 3} (search_4_3)

def search_4_3_5_6 : TriangulationSearch.Complex := insert {6, 1, 5} (search_4_3_5)

def search_4_3_5_6_5 : TriangulationSearch.Complex := insert {5, 2, 3} (search_4_3_5_6)

theorem search_4_3_5_6_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_3_5_6_5) = true := by
  decide +kernel

def search_4_3_5_6_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_4_3_5_6)

theorem search_4_3_5_6_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_3_5_6_6) = true := by
  decide +kernel

def search_4_3_5_6_7 : TriangulationSearch.Complex := insert {7, 2, 3} (search_4_3_5_6)

theorem search_4_3_5_6_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_3_5_6_7) = true := by
  decide +kernel

def search_4_3_5_6_8 : TriangulationSearch.Complex := insert {8, 2, 3} (search_4_3_5_6)

theorem search_4_3_5_6_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_3_5_6_8) = true := by
  decide +kernel

theorem search_4_3_5_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_3_5_6) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_5_6) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_5_6) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_5_6) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_5_6) {3, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_5_6) {4, 2, 3}) h).elim
  · exact fun _ => search_4_3_5_6_5_checked
  · exact fun _ => search_4_3_5_6_6_checked
  · exact fun _ => search_4_3_5_6_7_checked
  · exact fun _ => search_4_3_5_6_8_checked

theorem search_4_3_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_4_3_5) = true := by
  refine check_succ_of_children (edge := (1, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_5) {0, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_5) {1, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_5) {2, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_5) {3, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_5) {4, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_5) {5, 1, 5}) h).elim
  · exact fun _ => search_4_3_5_6_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_5) {7, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_5) {8, 1, 5}) h).elim

def search_4_3_6 : TriangulationSearch.Complex := insert {6, 1, 3} (search_4_3)

def search_4_3_6_5 : TriangulationSearch.Complex := insert {5, 2, 3} (search_4_3_6)

def search_4_3_6_5_5 : TriangulationSearch.Complex := insert {5, 2, 4} (search_4_3_6_5)

theorem search_4_3_6_5_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_3_6_5_5) = true := by
  decide +kernel

def search_4_3_6_5_6 : TriangulationSearch.Complex := insert {6, 2, 4} (search_4_3_6_5)

theorem search_4_3_6_5_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_3_6_5_6) = true := by
  decide +kernel

def search_4_3_6_5_7 : TriangulationSearch.Complex := insert {7, 2, 4} (search_4_3_6_5)

theorem search_4_3_6_5_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_3_6_5_7) = true := by
  decide +kernel

def search_4_3_6_5_8 : TriangulationSearch.Complex := insert {8, 2, 4} (search_4_3_6_5)

theorem search_4_3_6_5_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_3_6_5_8) = true := by
  decide +kernel

theorem search_4_3_6_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_3_6_5) = true := by
  refine check_succ_of_children (edge := (2, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_6_5) {0, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_6_5) {1, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_6_5) {2, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_6_5) {3, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_6_5) {4, 2, 4}) h).elim
  · exact fun _ => search_4_3_6_5_5_checked
  · exact fun _ => search_4_3_6_5_6_checked
  · exact fun _ => search_4_3_6_5_7_checked
  · exact fun _ => search_4_3_6_5_8_checked

def search_4_3_6_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_4_3_6)

def search_4_3_6_6_5 : TriangulationSearch.Complex := insert {5, 2, 4} (search_4_3_6_6)

theorem search_4_3_6_6_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_3_6_6_5) = true := by
  decide +kernel

def search_4_3_6_6_6 : TriangulationSearch.Complex := insert {6, 2, 4} (search_4_3_6_6)

theorem search_4_3_6_6_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_3_6_6_6) = true := by
  decide +kernel

def search_4_3_6_6_7 : TriangulationSearch.Complex := insert {7, 2, 4} (search_4_3_6_6)

theorem search_4_3_6_6_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_3_6_6_7) = true := by
  decide +kernel

def search_4_3_6_6_8 : TriangulationSearch.Complex := insert {8, 2, 4} (search_4_3_6_6)

theorem search_4_3_6_6_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_3_6_6_8) = true := by
  decide +kernel

theorem search_4_3_6_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_3_6_6) = true := by
  refine check_succ_of_children (edge := (2, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_6_6) {0, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_6_6) {1, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_6_6) {2, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_6_6) {3, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_6_6) {4, 2, 4}) h).elim
  · exact fun _ => search_4_3_6_6_5_checked
  · exact fun _ => search_4_3_6_6_6_checked
  · exact fun _ => search_4_3_6_6_7_checked
  · exact fun _ => search_4_3_6_6_8_checked

def search_4_3_6_7 : TriangulationSearch.Complex := insert {7, 2, 3} (search_4_3_6)

def search_4_3_6_7_5 : TriangulationSearch.Complex := insert {5, 2, 4} (search_4_3_6_7)

theorem search_4_3_6_7_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_3_6_7_5) = true := by
  decide +kernel

def search_4_3_6_7_6 : TriangulationSearch.Complex := insert {6, 2, 4} (search_4_3_6_7)

theorem search_4_3_6_7_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_3_6_7_6) = true := by
  decide +kernel

def search_4_3_6_7_7 : TriangulationSearch.Complex := insert {7, 2, 4} (search_4_3_6_7)

theorem search_4_3_6_7_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_3_6_7_7) = true := by
  decide +kernel

def search_4_3_6_7_8 : TriangulationSearch.Complex := insert {8, 2, 4} (search_4_3_6_7)

theorem search_4_3_6_7_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_3_6_7_8) = true := by
  decide +kernel

theorem search_4_3_6_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_3_6_7) = true := by
  refine check_succ_of_children (edge := (2, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_6_7) {0, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_6_7) {1, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_6_7) {2, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_6_7) {3, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_6_7) {4, 2, 4}) h).elim
  · exact fun _ => search_4_3_6_7_5_checked
  · exact fun _ => search_4_3_6_7_6_checked
  · exact fun _ => search_4_3_6_7_7_checked
  · exact fun _ => search_4_3_6_7_8_checked

def search_4_3_6_8 : TriangulationSearch.Complex := insert {8, 2, 3} (search_4_3_6)

def search_4_3_6_8_5 : TriangulationSearch.Complex := insert {5, 2, 4} (search_4_3_6_8)

theorem search_4_3_6_8_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_3_6_8_5) = true := by
  decide +kernel

def search_4_3_6_8_6 : TriangulationSearch.Complex := insert {6, 2, 4} (search_4_3_6_8)

theorem search_4_3_6_8_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_3_6_8_6) = true := by
  decide +kernel

def search_4_3_6_8_7 : TriangulationSearch.Complex := insert {7, 2, 4} (search_4_3_6_8)

theorem search_4_3_6_8_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_3_6_8_7) = true := by
  decide +kernel

def search_4_3_6_8_8 : TriangulationSearch.Complex := insert {8, 2, 4} (search_4_3_6_8)

theorem search_4_3_6_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_3_6_8_8) = true := by
  decide +kernel

theorem search_4_3_6_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_3_6_8) = true := by
  refine check_succ_of_children (edge := (2, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_6_8) {0, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_6_8) {1, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_6_8) {2, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_6_8) {3, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_6_8) {4, 2, 4}) h).elim
  · exact fun _ => search_4_3_6_8_5_checked
  · exact fun _ => search_4_3_6_8_6_checked
  · exact fun _ => search_4_3_6_8_7_checked
  · exact fun _ => search_4_3_6_8_8_checked

theorem search_4_3_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_4_3_6) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_6) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_6) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_6) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_6) {3, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_6) {4, 2, 3}) h).elim
  · exact fun _ => search_4_3_6_5_checked
  · exact fun _ => search_4_3_6_6_checked
  · exact fun _ => search_4_3_6_7_checked
  · exact fun _ => search_4_3_6_8_checked

def search_4_3_7 : TriangulationSearch.Complex := insert {7, 1, 3} (search_4_3)

def search_4_3_7_7 : TriangulationSearch.Complex := insert {7, 1, 6} (search_4_3_7)

def search_4_3_7_7_5 : TriangulationSearch.Complex := insert {5, 2, 3} (search_4_3_7_7)

theorem search_4_3_7_7_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_3_7_7_5) = true := by
  decide +kernel

def search_4_3_7_7_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_4_3_7_7)

theorem search_4_3_7_7_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_3_7_7_6) = true := by
  decide +kernel

def search_4_3_7_7_7 : TriangulationSearch.Complex := insert {7, 2, 3} (search_4_3_7_7)

def search_4_3_7_7_7_5 : TriangulationSearch.Complex := insert {5, 2, 4} (search_4_3_7_7_7)

theorem search_4_3_7_7_7_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_4_3_7_7_7_5) = true := by
  decide +kernel

def search_4_3_7_7_7_6 : TriangulationSearch.Complex := insert {6, 2, 4} (search_4_3_7_7_7)

theorem search_4_3_7_7_7_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_4_3_7_7_7_6) = true := by
  decide +kernel

def search_4_3_7_7_7_7 : TriangulationSearch.Complex := insert {7, 2, 4} (search_4_3_7_7_7)

theorem search_4_3_7_7_7_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_4_3_7_7_7_7) = true := by
  decide +kernel

def search_4_3_7_7_7_8 : TriangulationSearch.Complex := insert {8, 2, 4} (search_4_3_7_7_7)

theorem search_4_3_7_7_7_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_4_3_7_7_7_8) = true := by
  decide +kernel

theorem search_4_3_7_7_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_3_7_7_7) = true := by
  refine check_succ_of_children (edge := (2, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_7_7_7) {0, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_7_7_7) {1, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_7_7_7) {2, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_7_7_7) {3, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_7_7_7) {4, 2, 4}) h).elim
  · exact fun _ => search_4_3_7_7_7_5_checked
  · exact fun _ => search_4_3_7_7_7_6_checked
  · exact fun _ => search_4_3_7_7_7_7_checked
  · exact fun _ => search_4_3_7_7_7_8_checked

def search_4_3_7_7_8 : TriangulationSearch.Complex := insert {8, 2, 3} (search_4_3_7_7)

theorem search_4_3_7_7_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_3_7_7_8) = true := by
  decide +kernel

theorem search_4_3_7_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_3_7_7) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_7_7) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_7_7) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_7_7) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_7_7) {3, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_7_7) {4, 2, 3}) h).elim
  · exact fun _ => search_4_3_7_7_5_checked
  · exact fun _ => search_4_3_7_7_6_checked
  · exact fun _ => search_4_3_7_7_7_checked
  · exact fun _ => search_4_3_7_7_8_checked

theorem search_4_3_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_4_3_7) = true := by
  refine check_succ_of_children (edge := (1, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_7) {0, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_7) {1, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_7) {2, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_7) {3, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_7) {4, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_7) {5, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_7) {6, 1, 6}) h).elim
  · exact fun _ => search_4_3_7_7_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_7) {8, 1, 6}) h).elim

def search_4_3_8 : TriangulationSearch.Complex := insert {8, 1, 3} (search_4_3)

def search_4_3_8_8 : TriangulationSearch.Complex := insert {8, 1, 6} (search_4_3_8)

def search_4_3_8_8_5 : TriangulationSearch.Complex := insert {5, 2, 3} (search_4_3_8_8)

theorem search_4_3_8_8_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_3_8_8_5) = true := by
  decide +kernel

def search_4_3_8_8_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_4_3_8_8)

theorem search_4_3_8_8_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_3_8_8_6) = true := by
  decide +kernel

def search_4_3_8_8_7 : TriangulationSearch.Complex := insert {7, 2, 3} (search_4_3_8_8)

theorem search_4_3_8_8_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_3_8_8_7) = true := by
  decide +kernel

def search_4_3_8_8_8 : TriangulationSearch.Complex := insert {8, 2, 3} (search_4_3_8_8)

def search_4_3_8_8_8_5 : TriangulationSearch.Complex := insert {5, 2, 4} (search_4_3_8_8_8)

theorem search_4_3_8_8_8_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_4_3_8_8_8_5) = true := by
  decide +kernel

def search_4_3_8_8_8_6 : TriangulationSearch.Complex := insert {6, 2, 4} (search_4_3_8_8_8)

theorem search_4_3_8_8_8_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_4_3_8_8_8_6) = true := by
  decide +kernel

def search_4_3_8_8_8_7 : TriangulationSearch.Complex := insert {7, 2, 4} (search_4_3_8_8_8)

theorem search_4_3_8_8_8_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_4_3_8_8_8_7) = true := by
  decide +kernel

def search_4_3_8_8_8_8 : TriangulationSearch.Complex := insert {8, 2, 4} (search_4_3_8_8_8)

theorem search_4_3_8_8_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_4_3_8_8_8_8) = true := by
  decide +kernel

theorem search_4_3_8_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_3_8_8_8) = true := by
  refine check_succ_of_children (edge := (2, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_8_8_8) {0, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_8_8_8) {1, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_8_8_8) {2, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_8_8_8) {3, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_8_8_8) {4, 2, 4}) h).elim
  · exact fun _ => search_4_3_8_8_8_5_checked
  · exact fun _ => search_4_3_8_8_8_6_checked
  · exact fun _ => search_4_3_8_8_8_7_checked
  · exact fun _ => search_4_3_8_8_8_8_checked

theorem search_4_3_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_3_8_8) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_8_8) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_8_8) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_8_8) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_8_8) {3, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_8_8) {4, 2, 3}) h).elim
  · exact fun _ => search_4_3_8_8_5_checked
  · exact fun _ => search_4_3_8_8_6_checked
  · exact fun _ => search_4_3_8_8_7_checked
  · exact fun _ => search_4_3_8_8_8_checked

theorem search_4_3_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_4_3_8) = true := by
  refine check_succ_of_children (edge := (1, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_8) {0, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_8) {1, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_8) {2, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_8) {3, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_8) {4, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_8) {5, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_8) {6, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3_8) {7, 1, 6}) h).elim
  · exact fun _ => search_4_3_8_8_checked

theorem search_4_3_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      12 (search_4_3) = true := by
  refine check_succ_of_children (edge := (1, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3) {0, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3) {1, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3) {2, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3) {3, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_3) {4, 1, 3}) h).elim
  · exact fun _ => search_4_3_5_checked
  · exact fun _ => search_4_3_6_checked
  · exact fun _ => search_4_3_7_checked
  · exact fun _ => search_4_3_8_checked

def search_4_5 : TriangulationSearch.Complex := insert {5, 1, 4} (search_4)

def search_4_5_3 : TriangulationSearch.Complex := insert {3, 1, 5} (search_4_5)

def search_4_5_3_6 : TriangulationSearch.Complex := insert {6, 1, 3} (search_4_5_3)

def search_4_5_3_6_4 : TriangulationSearch.Complex := insert {4, 2, 3} (search_4_5_3_6)

theorem search_4_5_3_6_4_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_5_3_6_4) = true := by
  decide +kernel

def search_4_5_3_6_5 : TriangulationSearch.Complex := insert {5, 2, 3} (search_4_5_3_6)

theorem search_4_5_3_6_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_5_3_6_5) = true := by
  decide +kernel

def search_4_5_3_6_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_4_5_3_6)

theorem search_4_5_3_6_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_5_3_6_6) = true := by
  decide +kernel

theorem search_4_5_3_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_5_3_6) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_3_6) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_3_6) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_3_6) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_3_6) {3, 2, 3}) h).elim
  · exact fun _ => search_4_5_3_6_4_checked
  · exact fun _ => search_4_5_3_6_5_checked
  · exact fun _ => search_4_5_3_6_6_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_3_6) {7, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_3_6) {8, 2, 3}) h).elim

theorem search_4_5_3_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_4_5_3) = true := by
  refine check_succ_of_children (edge := (1, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_3) {0, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_3) {1, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_3) {2, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_3) {3, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_3) {4, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_3) {5, 1, 3}) h).elim
  · exact fun _ => search_4_5_3_6_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_3) {7, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_3) {8, 1, 3}) h).elim

def search_4_5_6 : TriangulationSearch.Complex := insert {6, 1, 5} (search_4_5)

def search_4_5_6_4 : TriangulationSearch.Complex := insert {4, 2, 3} (search_4_5_6)

theorem search_4_5_6_4_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_5_6_4) = true := by
  decide +kernel

def search_4_5_6_5 : TriangulationSearch.Complex := insert {5, 2, 3} (search_4_5_6)

theorem search_4_5_6_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_5_6_5) = true := by
  decide +kernel

def search_4_5_6_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_4_5_6)

theorem search_4_5_6_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_5_6_6) = true := by
  decide +kernel

def search_4_5_6_7 : TriangulationSearch.Complex := insert {7, 2, 3} (search_4_5_6)

theorem search_4_5_6_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_5_6_7) = true := by
  decide +kernel

def search_4_5_6_8 : TriangulationSearch.Complex := insert {8, 2, 3} (search_4_5_6)

theorem search_4_5_6_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_5_6_8) = true := by
  decide +kernel

theorem search_4_5_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_4_5_6) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_6) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_6) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_6) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_6) {3, 2, 3}) h).elim
  · exact fun _ => search_4_5_6_4_checked
  · exact fun _ => search_4_5_6_5_checked
  · exact fun _ => search_4_5_6_6_checked
  · exact fun _ => search_4_5_6_7_checked
  · exact fun _ => search_4_5_6_8_checked

def search_4_5_7 : TriangulationSearch.Complex := insert {7, 1, 5} (search_4_5)

def search_4_5_7_7 : TriangulationSearch.Complex := insert {7, 1, 6} (search_4_5_7)

def search_4_5_7_7_4 : TriangulationSearch.Complex := insert {4, 2, 3} (search_4_5_7_7)

theorem search_4_5_7_7_4_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_5_7_7_4) = true := by
  decide +kernel

def search_4_5_7_7_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_4_5_7_7)

theorem search_4_5_7_7_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_5_7_7_6) = true := by
  decide +kernel

def search_4_5_7_7_7 : TriangulationSearch.Complex := insert {7, 2, 3} (search_4_5_7_7)

theorem search_4_5_7_7_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_5_7_7_7) = true := by
  decide +kernel

def search_4_5_7_7_8 : TriangulationSearch.Complex := insert {8, 2, 3} (search_4_5_7_7)

theorem search_4_5_7_7_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_5_7_7_8) = true := by
  decide +kernel

theorem search_4_5_7_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_5_7_7) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_7_7) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_7_7) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_7_7) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_7_7) {3, 2, 3}) h).elim
  · exact fun _ => search_4_5_7_7_4_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_7_7) {5, 2, 3}) h).elim
  · exact fun _ => search_4_5_7_7_6_checked
  · exact fun _ => search_4_5_7_7_7_checked
  · exact fun _ => search_4_5_7_7_8_checked

theorem search_4_5_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_4_5_7) = true := by
  refine check_succ_of_children (edge := (1, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_7) {0, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_7) {1, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_7) {2, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_7) {3, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_7) {4, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_7) {5, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_7) {6, 1, 6}) h).elim
  · exact fun _ => search_4_5_7_7_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_7) {8, 1, 6}) h).elim

def search_4_5_8 : TriangulationSearch.Complex := insert {8, 1, 5} (search_4_5)

def search_4_5_8_8 : TriangulationSearch.Complex := insert {8, 1, 6} (search_4_5_8)

def search_4_5_8_8_4 : TriangulationSearch.Complex := insert {4, 2, 3} (search_4_5_8_8)

theorem search_4_5_8_8_4_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_5_8_8_4) = true := by
  decide +kernel

def search_4_5_8_8_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_4_5_8_8)

theorem search_4_5_8_8_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_5_8_8_6) = true := by
  decide +kernel

def search_4_5_8_8_7 : TriangulationSearch.Complex := insert {7, 2, 3} (search_4_5_8_8)

theorem search_4_5_8_8_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_5_8_8_7) = true := by
  decide +kernel

def search_4_5_8_8_8 : TriangulationSearch.Complex := insert {8, 2, 3} (search_4_5_8_8)

theorem search_4_5_8_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_5_8_8_8) = true := by
  decide +kernel

theorem search_4_5_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_5_8_8) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_8_8) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_8_8) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_8_8) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_8_8) {3, 2, 3}) h).elim
  · exact fun _ => search_4_5_8_8_4_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_8_8) {5, 2, 3}) h).elim
  · exact fun _ => search_4_5_8_8_6_checked
  · exact fun _ => search_4_5_8_8_7_checked
  · exact fun _ => search_4_5_8_8_8_checked

theorem search_4_5_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_4_5_8) = true := by
  refine check_succ_of_children (edge := (1, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_8) {0, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_8) {1, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_8) {2, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_8) {3, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_8) {4, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_8) {5, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_8) {6, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5_8) {7, 1, 6}) h).elim
  · exact fun _ => search_4_5_8_8_checked

theorem search_4_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      12 (search_4_5) = true := by
  refine check_succ_of_children (edge := (1, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5) {0, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5) {1, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5) {2, 1, 5}) h).elim
  · exact fun _ => search_4_5_3_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5) {4, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_5) {5, 1, 5}) h).elim
  · exact fun _ => search_4_5_6_checked
  · exact fun _ => search_4_5_7_checked
  · exact fun _ => search_4_5_8_checked

def search_4_6 : TriangulationSearch.Complex := insert {6, 1, 4} (search_4)

def search_4_6_4 : TriangulationSearch.Complex := insert {4, 2, 3} (search_4_6)

theorem search_4_6_4_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_4_6_4) = true := by
  decide +kernel

def search_4_6_5 : TriangulationSearch.Complex := insert {5, 2, 3} (search_4_6)

def search_4_6_5_5 : TriangulationSearch.Complex := insert {5, 2, 4} (search_4_6_5)

theorem search_4_6_5_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_6_5_5) = true := by
  decide +kernel

def search_4_6_5_6 : TriangulationSearch.Complex := insert {6, 2, 4} (search_4_6_5)

theorem search_4_6_5_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_6_5_6) = true := by
  decide +kernel

theorem search_4_6_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_4_6_5) = true := by
  refine check_succ_of_children (edge := (2, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_6_5) {0, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_6_5) {1, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_6_5) {2, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_6_5) {3, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_6_5) {4, 2, 4}) h).elim
  · exact fun _ => search_4_6_5_5_checked
  · exact fun _ => search_4_6_5_6_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_6_5) {7, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_6_5) {8, 2, 4}) h).elim

def search_4_6_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_4_6)

theorem search_4_6_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_4_6_6) = true := by
  decide +kernel

def search_4_6_7 : TriangulationSearch.Complex := insert {7, 2, 3} (search_4_6)

def search_4_6_7_5 : TriangulationSearch.Complex := insert {5, 2, 4} (search_4_6_7)

theorem search_4_6_7_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_6_7_5) = true := by
  decide +kernel

def search_4_6_7_6 : TriangulationSearch.Complex := insert {6, 2, 4} (search_4_6_7)

theorem search_4_6_7_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_6_7_6) = true := by
  decide +kernel

theorem search_4_6_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_4_6_7) = true := by
  refine check_succ_of_children (edge := (2, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_6_7) {0, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_6_7) {1, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_6_7) {2, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_6_7) {3, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_6_7) {4, 2, 4}) h).elim
  · exact fun _ => search_4_6_7_5_checked
  · exact fun _ => search_4_6_7_6_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_6_7) {7, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_6_7) {8, 2, 4}) h).elim

def search_4_6_8 : TriangulationSearch.Complex := insert {8, 2, 3} (search_4_6)

def search_4_6_8_5 : TriangulationSearch.Complex := insert {5, 2, 4} (search_4_6_8)

theorem search_4_6_8_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_6_8_5) = true := by
  decide +kernel

def search_4_6_8_6 : TriangulationSearch.Complex := insert {6, 2, 4} (search_4_6_8)

theorem search_4_6_8_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_6_8_6) = true := by
  decide +kernel

theorem search_4_6_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_4_6_8) = true := by
  refine check_succ_of_children (edge := (2, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_6_8) {0, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_6_8) {1, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_6_8) {2, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_6_8) {3, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_6_8) {4, 2, 4}) h).elim
  · exact fun _ => search_4_6_8_5_checked
  · exact fun _ => search_4_6_8_6_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_6_8) {7, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_6_8) {8, 2, 4}) h).elim

theorem search_4_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      12 (search_4_6) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_6) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_6) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_6) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_6) {3, 2, 3}) h).elim
  · exact fun _ => search_4_6_4_checked
  · exact fun _ => search_4_6_5_checked
  · exact fun _ => search_4_6_6_checked
  · exact fun _ => search_4_6_7_checked
  · exact fun _ => search_4_6_8_checked

def search_4_7 : TriangulationSearch.Complex := insert {7, 1, 4} (search_4)

def search_4_7_3 : TriangulationSearch.Complex := insert {3, 1, 6} (search_4_7)

def search_4_7_3_7 : TriangulationSearch.Complex := insert {7, 1, 3} (search_4_7_3)

def search_4_7_3_7_4 : TriangulationSearch.Complex := insert {4, 2, 3} (search_4_7_3_7)

theorem search_4_7_3_7_4_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_7_3_7_4) = true := by
  decide +kernel

def search_4_7_3_7_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_4_7_3_7)

theorem search_4_7_3_7_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_7_3_7_6) = true := by
  decide +kernel

def search_4_7_3_7_7 : TriangulationSearch.Complex := insert {7, 2, 3} (search_4_7_3_7)

theorem search_4_7_3_7_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_7_3_7_7) = true := by
  decide +kernel

theorem search_4_7_3_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_7_3_7) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_3_7) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_3_7) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_3_7) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_3_7) {3, 2, 3}) h).elim
  · exact fun _ => search_4_7_3_7_4_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_3_7) {5, 2, 3}) h).elim
  · exact fun _ => search_4_7_3_7_6_checked
  · exact fun _ => search_4_7_3_7_7_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_3_7) {8, 2, 3}) h).elim

theorem search_4_7_3_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_4_7_3) = true := by
  refine check_succ_of_children (edge := (1, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_3) {0, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_3) {1, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_3) {2, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_3) {3, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_3) {4, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_3) {5, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_3) {6, 1, 3}) h).elim
  · exact fun _ => search_4_7_3_7_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_3) {8, 1, 3}) h).elim

def search_4_7_5 : TriangulationSearch.Complex := insert {5, 1, 6} (search_4_7)

def search_4_7_5_7 : TriangulationSearch.Complex := insert {7, 1, 5} (search_4_7_5)

def search_4_7_5_7_4 : TriangulationSearch.Complex := insert {4, 2, 3} (search_4_7_5_7)

theorem search_4_7_5_7_4_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_7_5_7_4) = true := by
  decide +kernel

def search_4_7_5_7_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_4_7_5_7)

theorem search_4_7_5_7_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_7_5_7_6) = true := by
  decide +kernel

def search_4_7_5_7_7 : TriangulationSearch.Complex := insert {7, 2, 3} (search_4_7_5_7)

theorem search_4_7_5_7_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_7_5_7_7) = true := by
  decide +kernel

def search_4_7_5_7_8 : TriangulationSearch.Complex := insert {8, 2, 3} (search_4_7_5_7)

theorem search_4_7_5_7_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_7_5_7_8) = true := by
  decide +kernel

theorem search_4_7_5_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_7_5_7) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_5_7) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_5_7) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_5_7) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_5_7) {3, 2, 3}) h).elim
  · exact fun _ => search_4_7_5_7_4_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_5_7) {5, 2, 3}) h).elim
  · exact fun _ => search_4_7_5_7_6_checked
  · exact fun _ => search_4_7_5_7_7_checked
  · exact fun _ => search_4_7_5_7_8_checked

theorem search_4_7_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_4_7_5) = true := by
  refine check_succ_of_children (edge := (1, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_5) {0, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_5) {1, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_5) {2, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_5) {3, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_5) {4, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_5) {5, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_5) {6, 1, 5}) h).elim
  · exact fun _ => search_4_7_5_7_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_5) {8, 1, 5}) h).elim

def search_4_7_7 : TriangulationSearch.Complex := insert {7, 1, 6} (search_4_7)

def search_4_7_7_4 : TriangulationSearch.Complex := insert {4, 2, 3} (search_4_7_7)

def search_4_7_7_4_7 : TriangulationSearch.Complex := insert {7, 4, 5} (search_4_7_7_4)

def search_4_7_7_4_7_2 : TriangulationSearch.Complex := insert {2, 5, 6} (search_4_7_7_4_7)

theorem search_4_7_7_4_7_2_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_4_7_7_4_7_2) = true := by
  decide +kernel

def search_4_7_7_4_7_3 : TriangulationSearch.Complex := insert {3, 5, 6} (search_4_7_7_4_7)

theorem search_4_7_7_4_7_3_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_4_7_7_4_7_3) = true := by
  decide +kernel

def search_4_7_7_4_7_7 : TriangulationSearch.Complex := insert {7, 5, 6} (search_4_7_7_4_7)

theorem search_4_7_7_4_7_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_4_7_7_4_7_7) = true := by
  decide +kernel

def search_4_7_7_4_7_8 : TriangulationSearch.Complex := insert {8, 5, 6} (search_4_7_7_4_7)

theorem search_4_7_7_4_7_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_4_7_7_4_7_8) = true := by
  decide +kernel

theorem search_4_7_7_4_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_7_7_4_7) = true := by
  refine check_succ_of_children (edge := (5, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_7_4_7) {0, 5, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_7_4_7) {1, 5, 6}) h).elim
  · exact fun _ => search_4_7_7_4_7_2_checked
  · exact fun _ => search_4_7_7_4_7_3_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_7_4_7) {4, 5, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_7_4_7) {5, 5, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_7_4_7) {6, 5, 6}) h).elim
  · exact fun _ => search_4_7_7_4_7_7_checked
  · exact fun _ => search_4_7_7_4_7_8_checked

theorem search_4_7_7_4_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_7_7_4) = true := by
  refine check_succ_of_children (edge := (4, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_7_4) {0, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_7_4) {1, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_7_4) {2, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_7_4) {3, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_7_4) {4, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_7_4) {5, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_7_4) {6, 4, 5}) h).elim
  · exact fun _ => search_4_7_7_4_7_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_7_4) {8, 4, 5}) h).elim

def search_4_7_7_5 : TriangulationSearch.Complex := insert {5, 2, 3} (search_4_7_7)

def search_4_7_7_5_5 : TriangulationSearch.Complex := insert {5, 2, 4} (search_4_7_7_5)

theorem search_4_7_7_5_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_7_7_5_5) = true := by
  decide +kernel

def search_4_7_7_5_7 : TriangulationSearch.Complex := insert {7, 2, 4} (search_4_7_7_5)

theorem search_4_7_7_5_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_7_7_5_7) = true := by
  decide +kernel

theorem search_4_7_7_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_7_7_5) = true := by
  refine check_succ_of_children (edge := (2, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_7_5) {0, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_7_5) {1, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_7_5) {2, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_7_5) {3, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_7_5) {4, 2, 4}) h).elim
  · exact fun _ => search_4_7_7_5_5_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_7_5) {6, 2, 4}) h).elim
  · exact fun _ => search_4_7_7_5_7_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_7_5) {8, 2, 4}) h).elim

def search_4_7_7_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_4_7_7)

theorem search_4_7_7_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_7_7_6) = true := by
  decide +kernel

def search_4_7_7_7 : TriangulationSearch.Complex := insert {7, 2, 3} (search_4_7_7)

def search_4_7_7_7_5 : TriangulationSearch.Complex := insert {5, 2, 4} (search_4_7_7_7)

theorem search_4_7_7_7_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_7_7_7_5) = true := by
  decide +kernel

def search_4_7_7_7_7 : TriangulationSearch.Complex := insert {7, 2, 4} (search_4_7_7_7)

theorem search_4_7_7_7_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_7_7_7_7) = true := by
  decide +kernel

theorem search_4_7_7_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_7_7_7) = true := by
  refine check_succ_of_children (edge := (2, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_7_7) {0, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_7_7) {1, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_7_7) {2, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_7_7) {3, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_7_7) {4, 2, 4}) h).elim
  · exact fun _ => search_4_7_7_7_5_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_7_7) {6, 2, 4}) h).elim
  · exact fun _ => search_4_7_7_7_7_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_7_7) {8, 2, 4}) h).elim

def search_4_7_7_8 : TriangulationSearch.Complex := insert {8, 2, 3} (search_4_7_7)

theorem search_4_7_7_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_7_7_8) = true := by
  decide +kernel

theorem search_4_7_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_4_7_7) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_7) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_7) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_7) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_7) {3, 2, 3}) h).elim
  · exact fun _ => search_4_7_7_4_checked
  · exact fun _ => search_4_7_7_5_checked
  · exact fun _ => search_4_7_7_6_checked
  · exact fun _ => search_4_7_7_7_checked
  · exact fun _ => search_4_7_7_8_checked

def search_4_7_8 : TriangulationSearch.Complex := insert {8, 1, 6} (search_4_7)

def search_4_7_8_8 : TriangulationSearch.Complex := insert {8, 1, 7} (search_4_7_8)

def search_4_7_8_8_4 : TriangulationSearch.Complex := insert {4, 2, 3} (search_4_7_8_8)

def search_4_7_8_8_4_7 : TriangulationSearch.Complex := insert {7, 4, 5} (search_4_7_8_8_4)

def search_4_7_8_8_4_7_2 : TriangulationSearch.Complex := insert {2, 5, 6} (search_4_7_8_8_4_7)

theorem search_4_7_8_8_4_7_2_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      7 (search_4_7_8_8_4_7_2) = true := by
  decide +kernel

def search_4_7_8_8_4_7_3 : TriangulationSearch.Complex := insert {3, 5, 6} (search_4_7_8_8_4_7)

theorem search_4_7_8_8_4_7_3_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      7 (search_4_7_8_8_4_7_3) = true := by
  decide +kernel

def search_4_7_8_8_4_7_7 : TriangulationSearch.Complex := insert {7, 5, 6} (search_4_7_8_8_4_7)

theorem search_4_7_8_8_4_7_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      7 (search_4_7_8_8_4_7_7) = true := by
  decide +kernel

def search_4_7_8_8_4_7_8 : TriangulationSearch.Complex := insert {8, 5, 6} (search_4_7_8_8_4_7)

theorem search_4_7_8_8_4_7_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      7 (search_4_7_8_8_4_7_8) = true := by
  decide +kernel

theorem search_4_7_8_8_4_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_4_7_8_8_4_7) = true := by
  refine check_succ_of_children (edge := (5, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_8_8_4_7) {0, 5, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_8_8_4_7) {1, 5, 6}) h).elim
  · exact fun _ => search_4_7_8_8_4_7_2_checked
  · exact fun _ => search_4_7_8_8_4_7_3_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_8_8_4_7) {4, 5, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_8_8_4_7) {5, 5, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_8_8_4_7) {6, 5, 6}) h).elim
  · exact fun _ => search_4_7_8_8_4_7_7_checked
  · exact fun _ => search_4_7_8_8_4_7_8_checked

theorem search_4_7_8_8_4_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_7_8_8_4) = true := by
  refine check_succ_of_children (edge := (4, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_8_8_4) {0, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_8_8_4) {1, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_8_8_4) {2, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_8_8_4) {3, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_8_8_4) {4, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_8_8_4) {5, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_8_8_4) {6, 4, 5}) h).elim
  · exact fun _ => search_4_7_8_8_4_7_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_8_8_4) {8, 4, 5}) h).elim

def search_4_7_8_8_5 : TriangulationSearch.Complex := insert {5, 2, 3} (search_4_7_8_8)

theorem search_4_7_8_8_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_7_8_8_5) = true := by
  decide +kernel

def search_4_7_8_8_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_4_7_8_8)

theorem search_4_7_8_8_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_7_8_8_6) = true := by
  decide +kernel

def search_4_7_8_8_7 : TriangulationSearch.Complex := insert {7, 2, 3} (search_4_7_8_8)

theorem search_4_7_8_8_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_7_8_8_7) = true := by
  decide +kernel

def search_4_7_8_8_8 : TriangulationSearch.Complex := insert {8, 2, 3} (search_4_7_8_8)

theorem search_4_7_8_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_7_8_8_8) = true := by
  decide +kernel

theorem search_4_7_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_7_8_8) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_8_8) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_8_8) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_8_8) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_8_8) {3, 2, 3}) h).elim
  · exact fun _ => search_4_7_8_8_4_checked
  · exact fun _ => search_4_7_8_8_5_checked
  · exact fun _ => search_4_7_8_8_6_checked
  · exact fun _ => search_4_7_8_8_7_checked
  · exact fun _ => search_4_7_8_8_8_checked

theorem search_4_7_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_4_7_8) = true := by
  refine check_succ_of_children (edge := (1, 7)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_8) {0, 1, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_8) {1, 1, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_8) {2, 1, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_8) {3, 1, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_8) {4, 1, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_8) {5, 1, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_8) {6, 1, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7_8) {7, 1, 7}) h).elim
  · exact fun _ => search_4_7_8_8_checked

theorem search_4_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      12 (search_4_7) = true := by
  refine check_succ_of_children (edge := (1, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7) {0, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7) {1, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7) {2, 1, 6}) h).elim
  · exact fun _ => search_4_7_3_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7) {4, 1, 6}) h).elim
  · exact fun _ => search_4_7_5_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_7) {6, 1, 6}) h).elim
  · exact fun _ => search_4_7_7_checked
  · exact fun _ => search_4_7_8_checked

def search_4_8 : TriangulationSearch.Complex := insert {8, 1, 4} (search_4)

def search_4_8_3 : TriangulationSearch.Complex := insert {3, 1, 6} (search_4_8)

def search_4_8_3_8 : TriangulationSearch.Complex := insert {8, 1, 3} (search_4_8_3)

def search_4_8_3_8_4 : TriangulationSearch.Complex := insert {4, 2, 3} (search_4_8_3_8)

theorem search_4_8_3_8_4_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_8_3_8_4) = true := by
  decide +kernel

def search_4_8_3_8_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_4_8_3_8)

theorem search_4_8_3_8_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_8_3_8_6) = true := by
  decide +kernel

def search_4_8_3_8_8 : TriangulationSearch.Complex := insert {8, 2, 3} (search_4_8_3_8)

theorem search_4_8_3_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_8_3_8_8) = true := by
  decide +kernel

theorem search_4_8_3_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_8_3_8) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_3_8) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_3_8) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_3_8) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_3_8) {3, 2, 3}) h).elim
  · exact fun _ => search_4_8_3_8_4_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_3_8) {5, 2, 3}) h).elim
  · exact fun _ => search_4_8_3_8_6_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_3_8) {7, 2, 3}) h).elim
  · exact fun _ => search_4_8_3_8_8_checked

theorem search_4_8_3_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_4_8_3) = true := by
  refine check_succ_of_children (edge := (1, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_3) {0, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_3) {1, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_3) {2, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_3) {3, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_3) {4, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_3) {5, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_3) {6, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_3) {7, 1, 3}) h).elim
  · exact fun _ => search_4_8_3_8_checked

def search_4_8_5 : TriangulationSearch.Complex := insert {5, 1, 6} (search_4_8)

def search_4_8_5_8 : TriangulationSearch.Complex := insert {8, 1, 5} (search_4_8_5)

def search_4_8_5_8_4 : TriangulationSearch.Complex := insert {4, 2, 3} (search_4_8_5_8)

theorem search_4_8_5_8_4_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_8_5_8_4) = true := by
  decide +kernel

def search_4_8_5_8_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_4_8_5_8)

theorem search_4_8_5_8_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_8_5_8_6) = true := by
  decide +kernel

def search_4_8_5_8_7 : TriangulationSearch.Complex := insert {7, 2, 3} (search_4_8_5_8)

theorem search_4_8_5_8_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_8_5_8_7) = true := by
  decide +kernel

def search_4_8_5_8_8 : TriangulationSearch.Complex := insert {8, 2, 3} (search_4_8_5_8)

theorem search_4_8_5_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_8_5_8_8) = true := by
  decide +kernel

theorem search_4_8_5_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_8_5_8) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_5_8) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_5_8) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_5_8) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_5_8) {3, 2, 3}) h).elim
  · exact fun _ => search_4_8_5_8_4_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_5_8) {5, 2, 3}) h).elim
  · exact fun _ => search_4_8_5_8_6_checked
  · exact fun _ => search_4_8_5_8_7_checked
  · exact fun _ => search_4_8_5_8_8_checked

theorem search_4_8_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_4_8_5) = true := by
  refine check_succ_of_children (edge := (1, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_5) {0, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_5) {1, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_5) {2, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_5) {3, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_5) {4, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_5) {5, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_5) {6, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_5) {7, 1, 5}) h).elim
  · exact fun _ => search_4_8_5_8_checked

def search_4_8_7 : TriangulationSearch.Complex := insert {7, 1, 6} (search_4_8)

def search_4_8_7_8 : TriangulationSearch.Complex := insert {8, 1, 7} (search_4_8_7)

def search_4_8_7_8_4 : TriangulationSearch.Complex := insert {4, 2, 3} (search_4_8_7_8)

def search_4_8_7_8_4_8 : TriangulationSearch.Complex := insert {8, 4, 5} (search_4_8_7_8_4)

def search_4_8_7_8_4_8_2 : TriangulationSearch.Complex := insert {2, 5, 6} (search_4_8_7_8_4_8)

theorem search_4_8_7_8_4_8_2_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      7 (search_4_8_7_8_4_8_2) = true := by
  decide +kernel

def search_4_8_7_8_4_8_3 : TriangulationSearch.Complex := insert {3, 5, 6} (search_4_8_7_8_4_8)

theorem search_4_8_7_8_4_8_3_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      7 (search_4_8_7_8_4_8_3) = true := by
  decide +kernel

def search_4_8_7_8_4_8_7 : TriangulationSearch.Complex := insert {7, 5, 6} (search_4_8_7_8_4_8)

theorem search_4_8_7_8_4_8_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      7 (search_4_8_7_8_4_8_7) = true := by
  decide +kernel

def search_4_8_7_8_4_8_8 : TriangulationSearch.Complex := insert {8, 5, 6} (search_4_8_7_8_4_8)

theorem search_4_8_7_8_4_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      7 (search_4_8_7_8_4_8_8) = true := by
  decide +kernel

theorem search_4_8_7_8_4_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_4_8_7_8_4_8) = true := by
  refine check_succ_of_children (edge := (5, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_7_8_4_8) {0, 5, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_7_8_4_8) {1, 5, 6}) h).elim
  · exact fun _ => search_4_8_7_8_4_8_2_checked
  · exact fun _ => search_4_8_7_8_4_8_3_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_7_8_4_8) {4, 5, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_7_8_4_8) {5, 5, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_7_8_4_8) {6, 5, 6}) h).elim
  · exact fun _ => search_4_8_7_8_4_8_7_checked
  · exact fun _ => search_4_8_7_8_4_8_8_checked

theorem search_4_8_7_8_4_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_8_7_8_4) = true := by
  refine check_succ_of_children (edge := (4, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_7_8_4) {0, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_7_8_4) {1, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_7_8_4) {2, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_7_8_4) {3, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_7_8_4) {4, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_7_8_4) {5, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_7_8_4) {6, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_7_8_4) {7, 4, 5}) h).elim
  · exact fun _ => search_4_8_7_8_4_8_checked

def search_4_8_7_8_5 : TriangulationSearch.Complex := insert {5, 2, 3} (search_4_8_7_8)

theorem search_4_8_7_8_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_8_7_8_5) = true := by
  decide +kernel

def search_4_8_7_8_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_4_8_7_8)

theorem search_4_8_7_8_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_8_7_8_6) = true := by
  decide +kernel

def search_4_8_7_8_7 : TriangulationSearch.Complex := insert {7, 2, 3} (search_4_8_7_8)

theorem search_4_8_7_8_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_8_7_8_7) = true := by
  decide +kernel

def search_4_8_7_8_8 : TriangulationSearch.Complex := insert {8, 2, 3} (search_4_8_7_8)

theorem search_4_8_7_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_8_7_8_8) = true := by
  decide +kernel

theorem search_4_8_7_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_8_7_8) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_7_8) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_7_8) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_7_8) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_7_8) {3, 2, 3}) h).elim
  · exact fun _ => search_4_8_7_8_4_checked
  · exact fun _ => search_4_8_7_8_5_checked
  · exact fun _ => search_4_8_7_8_6_checked
  · exact fun _ => search_4_8_7_8_7_checked
  · exact fun _ => search_4_8_7_8_8_checked

theorem search_4_8_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_4_8_7) = true := by
  refine check_succ_of_children (edge := (1, 7)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_7) {0, 1, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_7) {1, 1, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_7) {2, 1, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_7) {3, 1, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_7) {4, 1, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_7) {5, 1, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_7) {6, 1, 7}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_7) {7, 1, 7}) h).elim
  · exact fun _ => search_4_8_7_8_checked

def search_4_8_8 : TriangulationSearch.Complex := insert {8, 1, 6} (search_4_8)

def search_4_8_8_4 : TriangulationSearch.Complex := insert {4, 2, 3} (search_4_8_8)

def search_4_8_8_4_8 : TriangulationSearch.Complex := insert {8, 4, 5} (search_4_8_8_4)

def search_4_8_8_4_8_2 : TriangulationSearch.Complex := insert {2, 5, 6} (search_4_8_8_4_8)

theorem search_4_8_8_4_8_2_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_4_8_8_4_8_2) = true := by
  decide +kernel

def search_4_8_8_4_8_3 : TriangulationSearch.Complex := insert {3, 5, 6} (search_4_8_8_4_8)

theorem search_4_8_8_4_8_3_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_4_8_8_4_8_3) = true := by
  decide +kernel

def search_4_8_8_4_8_7 : TriangulationSearch.Complex := insert {7, 5, 6} (search_4_8_8_4_8)

theorem search_4_8_8_4_8_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_4_8_8_4_8_7) = true := by
  decide +kernel

def search_4_8_8_4_8_8 : TriangulationSearch.Complex := insert {8, 5, 6} (search_4_8_8_4_8)

theorem search_4_8_8_4_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      8 (search_4_8_8_4_8_8) = true := by
  decide +kernel

theorem search_4_8_8_4_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_8_8_4_8) = true := by
  refine check_succ_of_children (edge := (5, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_8_4_8) {0, 5, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_8_4_8) {1, 5, 6}) h).elim
  · exact fun _ => search_4_8_8_4_8_2_checked
  · exact fun _ => search_4_8_8_4_8_3_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_8_4_8) {4, 5, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_8_4_8) {5, 5, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_8_4_8) {6, 5, 6}) h).elim
  · exact fun _ => search_4_8_8_4_8_7_checked
  · exact fun _ => search_4_8_8_4_8_8_checked

theorem search_4_8_8_4_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_8_8_4) = true := by
  refine check_succ_of_children (edge := (4, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_8_4) {0, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_8_4) {1, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_8_4) {2, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_8_4) {3, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_8_4) {4, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_8_4) {5, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_8_4) {6, 4, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_8_4) {7, 4, 5}) h).elim
  · exact fun _ => search_4_8_8_4_8_checked

def search_4_8_8_5 : TriangulationSearch.Complex := insert {5, 2, 3} (search_4_8_8)

def search_4_8_8_5_5 : TriangulationSearch.Complex := insert {5, 2, 4} (search_4_8_8_5)

theorem search_4_8_8_5_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_8_8_5_5) = true := by
  decide +kernel

def search_4_8_8_5_8 : TriangulationSearch.Complex := insert {8, 2, 4} (search_4_8_8_5)

theorem search_4_8_8_5_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_8_8_5_8) = true := by
  decide +kernel

theorem search_4_8_8_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_8_8_5) = true := by
  refine check_succ_of_children (edge := (2, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_8_5) {0, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_8_5) {1, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_8_5) {2, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_8_5) {3, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_8_5) {4, 2, 4}) h).elim
  · exact fun _ => search_4_8_8_5_5_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_8_5) {6, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_8_5) {7, 2, 4}) h).elim
  · exact fun _ => search_4_8_8_5_8_checked

def search_4_8_8_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_4_8_8)

theorem search_4_8_8_6_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_8_8_6) = true := by
  decide +kernel

def search_4_8_8_7 : TriangulationSearch.Complex := insert {7, 2, 3} (search_4_8_8)

theorem search_4_8_8_7_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_8_8_7) = true := by
  decide +kernel

def search_4_8_8_8 : TriangulationSearch.Complex := insert {8, 2, 3} (search_4_8_8)

def search_4_8_8_8_5 : TriangulationSearch.Complex := insert {5, 2, 4} (search_4_8_8_8)

theorem search_4_8_8_8_5_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_8_8_8_5) = true := by
  decide +kernel

def search_4_8_8_8_8 : TriangulationSearch.Complex := insert {8, 2, 4} (search_4_8_8_8)

theorem search_4_8_8_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      9 (search_4_8_8_8_8) = true := by
  decide +kernel

theorem search_4_8_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      10 (search_4_8_8_8) = true := by
  refine check_succ_of_children (edge := (2, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_8_8) {0, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_8_8) {1, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_8_8) {2, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_8_8) {3, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_8_8) {4, 2, 4}) h).elim
  · exact fun _ => search_4_8_8_8_5_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_8_8) {6, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_8_8) {7, 2, 4}) h).elim
  · exact fun _ => search_4_8_8_8_8_checked

theorem search_4_8_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      11 (search_4_8_8) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_8) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_8) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_8) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8_8) {3, 2, 3}) h).elim
  · exact fun _ => search_4_8_8_4_checked
  · exact fun _ => search_4_8_8_5_checked
  · exact fun _ => search_4_8_8_6_checked
  · exact fun _ => search_4_8_8_7_checked
  · exact fun _ => search_4_8_8_8_checked

theorem search_4_8_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      12 (search_4_8) = true := by
  refine check_succ_of_children (edge := (1, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8) {0, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8) {1, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8) {2, 1, 6}) h).elim
  · exact fun _ => search_4_8_3_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8) {4, 1, 6}) h).elim
  · exact fun _ => search_4_8_5_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4_8) {6, 1, 6}) h).elim
  · exact fun _ => search_4_8_7_checked
  · exact fun _ => search_4_8_8_checked

theorem search_4_checked :
    check 9 6 (fan 6) (accept targets witnesses 9)
      13 (search_4) = true := by
  refine check_succ_of_children (edge := (1, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4) {0, 1, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4) {1, 1, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4) {2, 1, 4}) h).elim
  · exact fun _ => search_4_3_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 6 (fan 6) (search_4) {4, 1, 4}) h).elim
  · exact fun _ => search_4_5_checked
  · exact fun _ => search_4_6_checked
  · exact fun _ => search_4_7_checked
  · exact fun _ => search_4_8_checked

end Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree6
