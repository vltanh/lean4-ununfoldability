module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree6.Witnesses

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree6

open TriangulationSearch

def search_4 : TriangulationSearch.Complex := insert {4, 1, 2} (fan 6)

def search_4_3 : TriangulationSearch.Complex := insert {3, 1, 4} (search_4)

def search_4_3_5 : TriangulationSearch.Complex := insert {5, 1, 3} (search_4_3)

def search_4_3_5_6 : TriangulationSearch.Complex := insert {6, 1, 5} (search_4_3_5)

def search_4_3_5_6_5 : TriangulationSearch.Complex := insert {5, 2, 3} (search_4_3_5_6)

theorem search_4_3_5_6_5_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      7 (search_4_3_5_6_5) = true := by
  decide +kernel

def search_4_3_5_6_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_4_3_5_6)

theorem search_4_3_5_6_6_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      7 (search_4_3_5_6_6) = true := by
  decide +kernel

def search_4_3_5_6_7 : TriangulationSearch.Complex := insert {7, 2, 3} (search_4_3_5_6)

theorem search_4_3_5_6_7_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      7 (search_4_3_5_6_7) = true := by
  decide +kernel

theorem search_4_3_5_6_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      8 (search_4_3_5_6) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_3_5_6) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_3_5_6) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_3_5_6) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_3_5_6) {3, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_3_5_6) {4, 2, 3}) h).elim
  · exact fun _ => search_4_3_5_6_5_checked
  · exact fun _ => search_4_3_5_6_6_checked
  · exact fun _ => search_4_3_5_6_7_checked

theorem search_4_3_5_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      9 (search_4_3_5) = true := by
  refine check_succ_of_children (edge := (1, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_3_5) {0, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_3_5) {1, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_3_5) {2, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_3_5) {3, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_3_5) {4, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_3_5) {5, 1, 5}) h).elim
  · exact fun _ => search_4_3_5_6_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_3_5) {7, 1, 5}) h).elim

def search_4_3_6 : TriangulationSearch.Complex := insert {6, 1, 3} (search_4_3)

def search_4_3_6_5 : TriangulationSearch.Complex := insert {5, 2, 3} (search_4_3_6)

theorem search_4_3_6_5_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      8 (search_4_3_6_5) = true := by
  decide +kernel

def search_4_3_6_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_4_3_6)

theorem search_4_3_6_6_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      8 (search_4_3_6_6) = true := by
  decide +kernel

def search_4_3_6_7 : TriangulationSearch.Complex := insert {7, 2, 3} (search_4_3_6)

theorem search_4_3_6_7_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      8 (search_4_3_6_7) = true := by
  decide +kernel

theorem search_4_3_6_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      9 (search_4_3_6) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_3_6) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_3_6) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_3_6) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_3_6) {3, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_3_6) {4, 2, 3}) h).elim
  · exact fun _ => search_4_3_6_5_checked
  · exact fun _ => search_4_3_6_6_checked
  · exact fun _ => search_4_3_6_7_checked

def search_4_3_7 : TriangulationSearch.Complex := insert {7, 1, 3} (search_4_3)

def search_4_3_7_7 : TriangulationSearch.Complex := insert {7, 1, 6} (search_4_3_7)

theorem search_4_3_7_7_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      8 (search_4_3_7_7) = true := by
  decide +kernel

theorem search_4_3_7_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      9 (search_4_3_7) = true := by
  refine check_succ_of_children (edge := (1, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_3_7) {0, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_3_7) {1, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_3_7) {2, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_3_7) {3, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_3_7) {4, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_3_7) {5, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_3_7) {6, 1, 6}) h).elim
  · exact fun _ => search_4_3_7_7_checked

theorem search_4_3_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      10 (search_4_3) = true := by
  refine check_succ_of_children (edge := (1, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_3) {0, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_3) {1, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_3) {2, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_3) {3, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_3) {4, 1, 3}) h).elim
  · exact fun _ => search_4_3_5_checked
  · exact fun _ => search_4_3_6_checked
  · exact fun _ => search_4_3_7_checked

def search_4_5 : TriangulationSearch.Complex := insert {5, 1, 4} (search_4)

def search_4_5_3 : TriangulationSearch.Complex := insert {3, 1, 5} (search_4_5)

theorem search_4_5_3_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      9 (search_4_5_3) = true := by
  decide +kernel

def search_4_5_6 : TriangulationSearch.Complex := insert {6, 1, 5} (search_4_5)

def search_4_5_6_4 : TriangulationSearch.Complex := insert {4, 2, 3} (search_4_5_6)

theorem search_4_5_6_4_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      8 (search_4_5_6_4) = true := by
  decide +kernel

def search_4_5_6_5 : TriangulationSearch.Complex := insert {5, 2, 3} (search_4_5_6)

theorem search_4_5_6_5_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      8 (search_4_5_6_5) = true := by
  decide +kernel

def search_4_5_6_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_4_5_6)

theorem search_4_5_6_6_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      8 (search_4_5_6_6) = true := by
  decide +kernel

def search_4_5_6_7 : TriangulationSearch.Complex := insert {7, 2, 3} (search_4_5_6)

theorem search_4_5_6_7_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      8 (search_4_5_6_7) = true := by
  decide +kernel

theorem search_4_5_6_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      9 (search_4_5_6) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_5_6) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_5_6) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_5_6) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_5_6) {3, 2, 3}) h).elim
  · exact fun _ => search_4_5_6_4_checked
  · exact fun _ => search_4_5_6_5_checked
  · exact fun _ => search_4_5_6_6_checked
  · exact fun _ => search_4_5_6_7_checked

def search_4_5_7 : TriangulationSearch.Complex := insert {7, 1, 5} (search_4_5)

theorem search_4_5_7_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      9 (search_4_5_7) = true := by
  decide +kernel

theorem search_4_5_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      10 (search_4_5) = true := by
  refine check_succ_of_children (edge := (1, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_5) {0, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_5) {1, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_5) {2, 1, 5}) h).elim
  · exact fun _ => search_4_5_3_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_5) {4, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_5) {5, 1, 5}) h).elim
  · exact fun _ => search_4_5_6_checked
  · exact fun _ => search_4_5_7_checked

def search_4_6 : TriangulationSearch.Complex := insert {6, 1, 4} (search_4)

def search_4_6_4 : TriangulationSearch.Complex := insert {4, 2, 3} (search_4_6)

theorem search_4_6_4_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      9 (search_4_6_4) = true := by
  decide +kernel

def search_4_6_5 : TriangulationSearch.Complex := insert {5, 2, 3} (search_4_6)

theorem search_4_6_5_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      9 (search_4_6_5) = true := by
  decide +kernel

def search_4_6_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_4_6)

theorem search_4_6_6_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      9 (search_4_6_6) = true := by
  decide +kernel

def search_4_6_7 : TriangulationSearch.Complex := insert {7, 2, 3} (search_4_6)

theorem search_4_6_7_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      9 (search_4_6_7) = true := by
  decide +kernel

theorem search_4_6_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      10 (search_4_6) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_6) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_6) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_6) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_6) {3, 2, 3}) h).elim
  · exact fun _ => search_4_6_4_checked
  · exact fun _ => search_4_6_5_checked
  · exact fun _ => search_4_6_6_checked
  · exact fun _ => search_4_6_7_checked

def search_4_7 : TriangulationSearch.Complex := insert {7, 1, 4} (search_4)

def search_4_7_3 : TriangulationSearch.Complex := insert {3, 1, 6} (search_4_7)

theorem search_4_7_3_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      9 (search_4_7_3) = true := by
  decide +kernel

def search_4_7_5 : TriangulationSearch.Complex := insert {5, 1, 6} (search_4_7)

theorem search_4_7_5_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      9 (search_4_7_5) = true := by
  decide +kernel

def search_4_7_7 : TriangulationSearch.Complex := insert {7, 1, 6} (search_4_7)

def search_4_7_7_4 : TriangulationSearch.Complex := insert {4, 2, 3} (search_4_7_7)

theorem search_4_7_7_4_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      8 (search_4_7_7_4) = true := by
  decide +kernel

def search_4_7_7_5 : TriangulationSearch.Complex := insert {5, 2, 3} (search_4_7_7)

theorem search_4_7_7_5_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      8 (search_4_7_7_5) = true := by
  decide +kernel

def search_4_7_7_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_4_7_7)

theorem search_4_7_7_6_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      8 (search_4_7_7_6) = true := by
  decide +kernel

def search_4_7_7_7 : TriangulationSearch.Complex := insert {7, 2, 3} (search_4_7_7)

theorem search_4_7_7_7_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      8 (search_4_7_7_7) = true := by
  decide +kernel

theorem search_4_7_7_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      9 (search_4_7_7) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_7_7) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_7_7) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_7_7) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_7_7) {3, 2, 3}) h).elim
  · exact fun _ => search_4_7_7_4_checked
  · exact fun _ => search_4_7_7_5_checked
  · exact fun _ => search_4_7_7_6_checked
  · exact fun _ => search_4_7_7_7_checked

theorem search_4_7_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      10 (search_4_7) = true := by
  refine check_succ_of_children (edge := (1, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_7) {0, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_7) {1, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_7) {2, 1, 6}) h).elim
  · exact fun _ => search_4_7_3_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_7) {4, 1, 6}) h).elim
  · exact fun _ => search_4_7_5_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4_7) {6, 1, 6}) h).elim
  · exact fun _ => search_4_7_7_checked

theorem search_4_checked :
    check 8 6 (fan 6) (accept targets witnesses 8)
      11 (search_4) = true := by
  refine check_succ_of_children (edge := (1, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4) {0, 1, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4) {1, 1, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4) {2, 1, 4}) h).elim
  · exact fun _ => search_4_3_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 6 (fan 6) (search_4) {4, 1, 4}) h).elim
  · exact fun _ => search_4_5_checked
  · exact fun _ => search_4_6_checked
  · exact fun _ => search_4_7_checked

end Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree6
