module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree6.Witnesses

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree6

open TriangulationSearch

def search_7 : TriangulationSearch.Complex := insert {7, 1, 2} (fan 6)

def search_7_3 : TriangulationSearch.Complex := insert {3, 1, 6} (search_7)

def search_7_3_4 : TriangulationSearch.Complex := insert {4, 1, 3} (search_7_3)

theorem search_7_3_4_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      9 (search_7_3_4) = true := by
  decide +kernel

def search_7_3_5 : TriangulationSearch.Complex := insert {5, 1, 3} (search_7_3)

theorem search_7_3_5_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      9 (search_7_3_5) = true := by
  decide +kernel

def search_7_3_7 : TriangulationSearch.Complex := insert {7, 1, 3} (search_7_3)

def search_7_3_7_4 : TriangulationSearch.Complex := insert {4, 2, 3} (search_7_3_7)

theorem search_7_3_7_4_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      8 (search_7_3_7_4) = true := by
  decide +kernel

def search_7_3_7_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_7_3_7)

theorem search_7_3_7_6_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      8 (search_7_3_7_6) = true := by
  decide +kernel

def search_7_3_7_7 : TriangulationSearch.Complex := insert {7, 2, 3} (search_7_3_7)

theorem search_7_3_7_7_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      8 (search_7_3_7_7) = true := by
  decide +kernel

theorem search_7_3_7_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      9 (search_7_3_7) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_3_7) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_3_7) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_3_7) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_3_7) {3, 2, 3}) h).elim
  · exact fun _ => search_7_3_7_4_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_3_7) {5, 2, 3}) h).elim
  · exact fun _ => search_7_3_7_6_checked
  · exact fun _ => search_7_3_7_7_checked

theorem search_7_3_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      10 (search_7_3) = true := by
  refine check_succ_of_children (edge := (1, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_3) {0, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_3) {1, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_3) {2, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_3) {3, 1, 3}) h).elim
  · exact fun _ => search_7_3_4_checked
  · exact fun _ => search_7_3_5_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_3) {6, 1, 3}) h).elim
  · exact fun _ => search_7_3_7_checked

def search_7_4 : TriangulationSearch.Complex := insert {4, 1, 6} (search_7)

def search_7_4_3 : TriangulationSearch.Complex := insert {3, 1, 4} (search_7_4)

def search_7_4_3_7 : TriangulationSearch.Complex := insert {7, 1, 3} (search_7_4_3)

theorem search_7_4_3_7_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      8 (search_7_4_3_7) = true := by
  decide +kernel

theorem search_7_4_3_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      9 (search_7_4_3) = true := by
  refine check_succ_of_children (edge := (1, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_4_3) {0, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_4_3) {1, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_4_3) {2, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_4_3) {3, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_4_3) {4, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_4_3) {5, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_4_3) {6, 1, 3}) h).elim
  · exact fun _ => search_7_4_3_7_checked

def search_7_4_5 : TriangulationSearch.Complex := insert {5, 1, 4} (search_7_4)

theorem search_7_4_5_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      9 (search_7_4_5) = true := by
  decide +kernel

def search_7_4_7 : TriangulationSearch.Complex := insert {7, 1, 4} (search_7_4)

def search_7_4_7_5 : TriangulationSearch.Complex := insert {5, 2, 3} (search_7_4_7)

theorem search_7_4_7_5_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      8 (search_7_4_7_5) = true := by
  decide +kernel

def search_7_4_7_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_7_4_7)

theorem search_7_4_7_6_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      8 (search_7_4_7_6) = true := by
  decide +kernel

def search_7_4_7_7 : TriangulationSearch.Complex := insert {7, 2, 3} (search_7_4_7)

theorem search_7_4_7_7_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      8 (search_7_4_7_7) = true := by
  decide +kernel

theorem search_7_4_7_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      9 (search_7_4_7) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_4_7) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_4_7) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_4_7) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_4_7) {3, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_4_7) {4, 2, 3}) h).elim
  · exact fun _ => search_7_4_7_5_checked
  · exact fun _ => search_7_4_7_6_checked
  · exact fun _ => search_7_4_7_7_checked

theorem search_7_4_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      10 (search_7_4) = true := by
  refine check_succ_of_children (edge := (1, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_4) {0, 1, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_4) {1, 1, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_4) {2, 1, 4}) h).elim
  · exact fun _ => search_7_4_3_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_4) {4, 1, 4}) h).elim
  · exact fun _ => search_7_4_5_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_4) {6, 1, 4}) h).elim
  · exact fun _ => search_7_4_7_checked

def search_7_5 : TriangulationSearch.Complex := insert {5, 1, 6} (search_7)

def search_7_5_3 : TriangulationSearch.Complex := insert {3, 1, 5} (search_7_5)

theorem search_7_5_3_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      9 (search_7_5_3) = true := by
  decide +kernel

def search_7_5_4 : TriangulationSearch.Complex := insert {4, 1, 5} (search_7_5)

theorem search_7_5_4_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      9 (search_7_5_4) = true := by
  decide +kernel

def search_7_5_7 : TriangulationSearch.Complex := insert {7, 1, 5} (search_7_5)

def search_7_5_7_4 : TriangulationSearch.Complex := insert {4, 2, 3} (search_7_5_7)

theorem search_7_5_7_4_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      8 (search_7_5_7_4) = true := by
  decide +kernel

def search_7_5_7_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_7_5_7)

theorem search_7_5_7_6_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      8 (search_7_5_7_6) = true := by
  decide +kernel

def search_7_5_7_7 : TriangulationSearch.Complex := insert {7, 2, 3} (search_7_5_7)

theorem search_7_5_7_7_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      8 (search_7_5_7_7) = true := by
  decide +kernel

theorem search_7_5_7_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      9 (search_7_5_7) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_5_7) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_5_7) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_5_7) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_5_7) {3, 2, 3}) h).elim
  · exact fun _ => search_7_5_7_4_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_5_7) {5, 2, 3}) h).elim
  · exact fun _ => search_7_5_7_6_checked
  · exact fun _ => search_7_5_7_7_checked

theorem search_7_5_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      10 (search_7_5) = true := by
  refine check_succ_of_children (edge := (1, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_5) {0, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_5) {1, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_5) {2, 1, 5}) h).elim
  · exact fun _ => search_7_5_3_checked
  · exact fun _ => search_7_5_4_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_5) {5, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_5) {6, 1, 5}) h).elim
  · exact fun _ => search_7_5_7_checked

def search_7_7 : TriangulationSearch.Complex := insert {7, 1, 6} (search_7)

def search_7_7_4 : TriangulationSearch.Complex := insert {4, 2, 3} (search_7_7)

def search_7_7_4_5 : TriangulationSearch.Complex := insert {5, 2, 4} (search_7_7_4)

theorem search_7_7_4_5_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      8 (search_7_7_4_5) = true := by
  decide +kernel

def search_7_7_4_6 : TriangulationSearch.Complex := insert {6, 2, 4} (search_7_7_4)

theorem search_7_7_4_6_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      8 (search_7_7_4_6) = true := by
  decide +kernel

def search_7_7_4_7 : TriangulationSearch.Complex := insert {7, 2, 4} (search_7_7_4)

theorem search_7_7_4_7_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      8 (search_7_7_4_7) = true := by
  decide +kernel

theorem search_7_7_4_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      9 (search_7_7_4) = true := by
  refine check_succ_of_children (edge := (2, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_7_4) {0, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_7_4) {1, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_7_4) {2, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_7_4) {3, 2, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_7_4) {4, 2, 4}) h).elim
  · exact fun _ => search_7_7_4_5_checked
  · exact fun _ => search_7_7_4_6_checked
  · exact fun _ => search_7_7_4_7_checked

def search_7_7_5 : TriangulationSearch.Complex := insert {5, 2, 3} (search_7_7)

def search_7_7_5_4 : TriangulationSearch.Complex := insert {4, 2, 5} (search_7_7_5)

theorem search_7_7_5_4_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      8 (search_7_7_5_4) = true := by
  decide +kernel

def search_7_7_5_6 : TriangulationSearch.Complex := insert {6, 2, 5} (search_7_7_5)

theorem search_7_7_5_6_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      8 (search_7_7_5_6) = true := by
  decide +kernel

def search_7_7_5_7 : TriangulationSearch.Complex := insert {7, 2, 5} (search_7_7_5)

theorem search_7_7_5_7_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      8 (search_7_7_5_7) = true := by
  decide +kernel

theorem search_7_7_5_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      9 (search_7_7_5) = true := by
  refine check_succ_of_children (edge := (2, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_7_5) {0, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_7_5) {1, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_7_5) {2, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_7_5) {3, 2, 5}) h).elim
  · exact fun _ => search_7_7_5_4_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_7_5) {5, 2, 5}) h).elim
  · exact fun _ => search_7_7_5_6_checked
  · exact fun _ => search_7_7_5_7_checked

def search_7_7_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_7_7)

def search_7_7_6_5 : TriangulationSearch.Complex := insert {5, 2, 6} (search_7_7_6)

theorem search_7_7_6_5_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      8 (search_7_7_6_5) = true := by
  decide +kernel

def search_7_7_6_7 : TriangulationSearch.Complex := insert {7, 2, 6} (search_7_7_6)

theorem search_7_7_6_7_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      8 (search_7_7_6_7) = true := by
  decide +kernel

theorem search_7_7_6_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      9 (search_7_7_6) = true := by
  refine check_succ_of_children (edge := (2, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_7_6) {0, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_7_6) {1, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_7_6) {2, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_7_6) {3, 2, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_7_6) {4, 2, 6}) h).elim
  · exact fun _ => search_7_7_6_5_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_7_6) {6, 2, 6}) h).elim
  · exact fun _ => search_7_7_6_7_checked

def search_7_7_7 : TriangulationSearch.Complex := insert {7, 2, 3} (search_7_7)

def search_7_7_7_1 : TriangulationSearch.Complex := insert {1, 3, 4} (search_7_7_7)

theorem search_7_7_7_1_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      8 (search_7_7_7_1) = true := by
  decide +kernel

def search_7_7_7_5 : TriangulationSearch.Complex := insert {5, 3, 4} (search_7_7_7)

theorem search_7_7_7_5_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      8 (search_7_7_7_5) = true := by
  decide +kernel

def search_7_7_7_6 : TriangulationSearch.Complex := insert {6, 3, 4} (search_7_7_7)

theorem search_7_7_7_6_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      8 (search_7_7_7_6) = true := by
  decide +kernel

def search_7_7_7_7 : TriangulationSearch.Complex := insert {7, 3, 4} (search_7_7_7)

theorem search_7_7_7_7_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      8 (search_7_7_7_7) = true := by
  decide +kernel

theorem search_7_7_7_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      9 (search_7_7_7) = true := by
  refine check_succ_of_children (edge := (3, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_7_7) {0, 3, 4}) h).elim
  · exact fun _ => search_7_7_7_1_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_7_7) {2, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_7_7) {3, 3, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_7_7) {4, 3, 4}) h).elim
  · exact fun _ => search_7_7_7_5_checked
  · exact fun _ => search_7_7_7_6_checked
  · exact fun _ => search_7_7_7_7_checked

theorem search_7_7_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      10 (search_7_7) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_7) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_7) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_7) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7_7) {3, 2, 3}) h).elim
  · exact fun _ => search_7_7_4_checked
  · exact fun _ => search_7_7_5_checked
  · exact fun _ => search_7_7_6_checked
  · exact fun _ => search_7_7_7_checked

theorem search_7_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      11 (search_7) = true := by
  refine check_succ_of_children (edge := (1, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7) {0, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7) {1, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7) {2, 1, 6}) h).elim
  · exact fun _ => search_7_3_checked
  · exact fun _ => search_7_4_checked
  · exact fun _ => search_7_5_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_7) {6, 1, 6}) h).elim
  · exact fun _ => search_7_7_checked

end Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree6
