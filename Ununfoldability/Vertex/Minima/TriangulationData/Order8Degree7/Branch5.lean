module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree7.Witnesses

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree7

open TriangulationSearch

def search_5 : TriangulationSearch.Complex := insert {5, 1, 2} (fan 7)

def search_5_3 : TriangulationSearch.Complex := insert {3, 1, 5} (search_5)

def search_5_3_4 : TriangulationSearch.Complex := insert {4, 1, 3} (search_5_3)

theorem search_5_3_4_checked :
    check 8 7 (fan 7) (accept targets witnesses 8)
      9 (search_5_3_4) = true := by
  decide +kernel

def search_5_3_6 : TriangulationSearch.Complex := insert {6, 1, 3} (search_5_3)

theorem search_5_3_6_checked :
    check 8 7 (fan 7) (accept targets witnesses 8)
      9 (search_5_3_6) = true := by
  decide +kernel

def search_5_3_7 : TriangulationSearch.Complex := insert {7, 1, 3} (search_5_3)

def search_5_3_7_4 : TriangulationSearch.Complex := insert {4, 2, 3} (search_5_3_7)

theorem search_5_3_7_4_checked :
    check 8 7 (fan 7) (accept targets witnesses 8)
      8 (search_5_3_7_4) = true := by
  decide +kernel

def search_5_3_7_5 : TriangulationSearch.Complex := insert {5, 2, 3} (search_5_3_7)

theorem search_5_3_7_5_checked :
    check 8 7 (fan 7) (accept targets witnesses 8)
      8 (search_5_3_7_5) = true := by
  decide +kernel

def search_5_3_7_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_5_3_7)

theorem search_5_3_7_6_checked :
    check 8 7 (fan 7) (accept targets witnesses 8)
      8 (search_5_3_7_6) = true := by
  decide +kernel

def search_5_3_7_7 : TriangulationSearch.Complex := insert {7, 2, 3} (search_5_3_7)

theorem search_5_3_7_7_checked :
    check 8 7 (fan 7) (accept targets witnesses 8)
      8 (search_5_3_7_7) = true := by
  decide +kernel

theorem search_5_3_7_checked :
    check 8 7 (fan 7) (accept targets witnesses 8)
      9 (search_5_3_7) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 7 (fan 7) (search_5_3_7) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 7 (fan 7) (search_5_3_7) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 7 (fan 7) (search_5_3_7) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 7 (fan 7) (search_5_3_7) {3, 2, 3}) h).elim
  · exact fun _ => search_5_3_7_4_checked
  · exact fun _ => search_5_3_7_5_checked
  · exact fun _ => search_5_3_7_6_checked
  · exact fun _ => search_5_3_7_7_checked

theorem search_5_3_checked :
    check 8 7 (fan 7) (accept targets witnesses 8)
      10 (search_5_3) = true := by
  refine check_succ_of_children (edge := (1, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 7 (fan 7) (search_5_3) {0, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 7 (fan 7) (search_5_3) {1, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 7 (fan 7) (search_5_3) {2, 1, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 7 (fan 7) (search_5_3) {3, 1, 3}) h).elim
  · exact fun _ => search_5_3_4_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 7 (fan 7) (search_5_3) {5, 1, 3}) h).elim
  · exact fun _ => search_5_3_6_checked
  · exact fun _ => search_5_3_7_checked

def search_5_4 : TriangulationSearch.Complex := insert {4, 1, 5} (search_5)

def search_5_4_3 : TriangulationSearch.Complex := insert {3, 1, 4} (search_5_4)

theorem search_5_4_3_checked :
    check 8 7 (fan 7) (accept targets witnesses 8)
      9 (search_5_4_3) = true := by
  decide +kernel

def search_5_4_6 : TriangulationSearch.Complex := insert {6, 1, 4} (search_5_4)

theorem search_5_4_6_checked :
    check 8 7 (fan 7) (accept targets witnesses 8)
      9 (search_5_4_6) = true := by
  decide +kernel

def search_5_4_7 : TriangulationSearch.Complex := insert {7, 1, 4} (search_5_4)

def search_5_4_7_4 : TriangulationSearch.Complex := insert {4, 2, 3} (search_5_4_7)

theorem search_5_4_7_4_checked :
    check 8 7 (fan 7) (accept targets witnesses 8)
      8 (search_5_4_7_4) = true := by
  decide +kernel

def search_5_4_7_5 : TriangulationSearch.Complex := insert {5, 2, 3} (search_5_4_7)

theorem search_5_4_7_5_checked :
    check 8 7 (fan 7) (accept targets witnesses 8)
      8 (search_5_4_7_5) = true := by
  decide +kernel

def search_5_4_7_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_5_4_7)

theorem search_5_4_7_6_checked :
    check 8 7 (fan 7) (accept targets witnesses 8)
      8 (search_5_4_7_6) = true := by
  decide +kernel

def search_5_4_7_7 : TriangulationSearch.Complex := insert {7, 2, 3} (search_5_4_7)

theorem search_5_4_7_7_checked :
    check 8 7 (fan 7) (accept targets witnesses 8)
      8 (search_5_4_7_7) = true := by
  decide +kernel

theorem search_5_4_7_checked :
    check 8 7 (fan 7) (accept targets witnesses 8)
      9 (search_5_4_7) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 7 (fan 7) (search_5_4_7) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 7 (fan 7) (search_5_4_7) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 7 (fan 7) (search_5_4_7) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 7 (fan 7) (search_5_4_7) {3, 2, 3}) h).elim
  · exact fun _ => search_5_4_7_4_checked
  · exact fun _ => search_5_4_7_5_checked
  · exact fun _ => search_5_4_7_6_checked
  · exact fun _ => search_5_4_7_7_checked

theorem search_5_4_checked :
    check 8 7 (fan 7) (accept targets witnesses 8)
      10 (search_5_4) = true := by
  refine check_succ_of_children (edge := (1, 4)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 7 (fan 7) (search_5_4) {0, 1, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 7 (fan 7) (search_5_4) {1, 1, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 7 (fan 7) (search_5_4) {2, 1, 4}) h).elim
  · exact fun _ => search_5_4_3_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 7 (fan 7) (search_5_4) {4, 1, 4}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 7 (fan 7) (search_5_4) {5, 1, 4}) h).elim
  · exact fun _ => search_5_4_6_checked
  · exact fun _ => search_5_4_7_checked

def search_5_6 : TriangulationSearch.Complex := insert {6, 1, 5} (search_5)

def search_5_6_3 : TriangulationSearch.Complex := insert {3, 1, 6} (search_5_6)

theorem search_5_6_3_checked :
    check 8 7 (fan 7) (accept targets witnesses 8)
      9 (search_5_6_3) = true := by
  decide +kernel

def search_5_6_4 : TriangulationSearch.Complex := insert {4, 1, 6} (search_5_6)

theorem search_5_6_4_checked :
    check 8 7 (fan 7) (accept targets witnesses 8)
      9 (search_5_6_4) = true := by
  decide +kernel

def search_5_6_7 : TriangulationSearch.Complex := insert {7, 1, 6} (search_5_6)

def search_5_6_7_4 : TriangulationSearch.Complex := insert {4, 2, 3} (search_5_6_7)

theorem search_5_6_7_4_checked :
    check 8 7 (fan 7) (accept targets witnesses 8)
      8 (search_5_6_7_4) = true := by
  decide +kernel

def search_5_6_7_5 : TriangulationSearch.Complex := insert {5, 2, 3} (search_5_6_7)

theorem search_5_6_7_5_checked :
    check 8 7 (fan 7) (accept targets witnesses 8)
      8 (search_5_6_7_5) = true := by
  decide +kernel

def search_5_6_7_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_5_6_7)

theorem search_5_6_7_6_checked :
    check 8 7 (fan 7) (accept targets witnesses 8)
      8 (search_5_6_7_6) = true := by
  decide +kernel

def search_5_6_7_7 : TriangulationSearch.Complex := insert {7, 2, 3} (search_5_6_7)

theorem search_5_6_7_7_checked :
    check 8 7 (fan 7) (accept targets witnesses 8)
      8 (search_5_6_7_7) = true := by
  decide +kernel

theorem search_5_6_7_checked :
    check 8 7 (fan 7) (accept targets witnesses 8)
      9 (search_5_6_7) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 7 (fan 7) (search_5_6_7) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 7 (fan 7) (search_5_6_7) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 7 (fan 7) (search_5_6_7) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 7 (fan 7) (search_5_6_7) {3, 2, 3}) h).elim
  · exact fun _ => search_5_6_7_4_checked
  · exact fun _ => search_5_6_7_5_checked
  · exact fun _ => search_5_6_7_6_checked
  · exact fun _ => search_5_6_7_7_checked

theorem search_5_6_checked :
    check 8 7 (fan 7) (accept targets witnesses 8)
      10 (search_5_6) = true := by
  refine check_succ_of_children (edge := (1, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 7 (fan 7) (search_5_6) {0, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 7 (fan 7) (search_5_6) {1, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 7 (fan 7) (search_5_6) {2, 1, 6}) h).elim
  · exact fun _ => search_5_6_3_checked
  · exact fun _ => search_5_6_4_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 7 (fan 7) (search_5_6) {5, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 7 (fan 7) (search_5_6) {6, 1, 6}) h).elim
  · exact fun _ => search_5_6_7_checked

def search_5_7 : TriangulationSearch.Complex := insert {7, 1, 5} (search_5)

def search_5_7_4 : TriangulationSearch.Complex := insert {4, 2, 3} (search_5_7)

theorem search_5_7_4_checked :
    check 8 7 (fan 7) (accept targets witnesses 8)
      9 (search_5_7_4) = true := by
  decide +kernel

def search_5_7_5 : TriangulationSearch.Complex := insert {5, 2, 3} (search_5_7)

theorem search_5_7_5_checked :
    check 8 7 (fan 7) (accept targets witnesses 8)
      9 (search_5_7_5) = true := by
  decide +kernel

def search_5_7_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_5_7)

theorem search_5_7_6_checked :
    check 8 7 (fan 7) (accept targets witnesses 8)
      9 (search_5_7_6) = true := by
  decide +kernel

def search_5_7_7 : TriangulationSearch.Complex := insert {7, 2, 3} (search_5_7)

theorem search_5_7_7_checked :
    check 8 7 (fan 7) (accept targets witnesses 8)
      9 (search_5_7_7) = true := by
  decide +kernel

theorem search_5_7_checked :
    check 8 7 (fan 7) (accept targets witnesses 8)
      10 (search_5_7) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 7 (fan 7) (search_5_7) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 7 (fan 7) (search_5_7) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 7 (fan 7) (search_5_7) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 7 (fan 7) (search_5_7) {3, 2, 3}) h).elim
  · exact fun _ => search_5_7_4_checked
  · exact fun _ => search_5_7_5_checked
  · exact fun _ => search_5_7_6_checked
  · exact fun _ => search_5_7_7_checked

theorem search_5_checked :
    check 8 7 (fan 7) (accept targets witnesses 8)
      11 (search_5) = true := by
  refine check_succ_of_children (edge := (1, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 7 (fan 7) (search_5) {0, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 7 (fan 7) (search_5) {1, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 7 (fan 7) (search_5) {2, 1, 5}) h).elim
  · exact fun _ => search_5_3_checked
  · exact fun _ => search_5_4_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 7 (fan 7) (search_5) {5, 1, 5}) h).elim
  · exact fun _ => search_5_6_checked
  · exact fun _ => search_5_7_checked

end Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree7
