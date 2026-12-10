module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree5.Witnesses

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree5

open TriangulationSearch

def search_7 : TriangulationSearch.Complex := insert {7, 1, 2} (fan 5)

def search_7_3 : TriangulationSearch.Complex := insert {3, 1, 5} (search_7)

theorem search_7_3_checked :
    check 8 5 (fan 5) (accept targets witnesses 8)
      10 (search_7_3) = true := by
  decide +kernel

def search_7_4 : TriangulationSearch.Complex := insert {4, 1, 5} (search_7)

theorem search_7_4_checked :
    check 8 5 (fan 5) (accept targets witnesses 8)
      10 (search_7_4) = true := by
  decide +kernel

def search_7_6 : TriangulationSearch.Complex := insert {6, 1, 5} (search_7)

def search_7_6_7 : TriangulationSearch.Complex := insert {7, 1, 6} (search_7_6)

def search_7_6_7_4 : TriangulationSearch.Complex := insert {4, 2, 3} (search_7_6_7)

theorem search_7_6_7_4_checked :
    check 8 5 (fan 5) (accept targets witnesses 8)
      8 (search_7_6_7_4) = true := by
  decide +kernel

def search_7_6_7_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_7_6_7)

theorem search_7_6_7_6_checked :
    check 8 5 (fan 5) (accept targets witnesses 8)
      8 (search_7_6_7_6) = true := by
  decide +kernel

def search_7_6_7_7 : TriangulationSearch.Complex := insert {7, 2, 3} (search_7_6_7)

theorem search_7_6_7_7_checked :
    check 8 5 (fan 5) (accept targets witnesses 8)
      8 (search_7_6_7_7) = true := by
  decide +kernel

theorem search_7_6_7_checked :
    check 8 5 (fan 5) (accept targets witnesses 8)
      9 (search_7_6_7) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 5 (fan 5) (search_7_6_7) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 5 (fan 5) (search_7_6_7) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 5 (fan 5) (search_7_6_7) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 5 (fan 5) (search_7_6_7) {3, 2, 3}) h).elim
  · exact fun _ => search_7_6_7_4_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 5 (fan 5) (search_7_6_7) {5, 2, 3}) h).elim
  · exact fun _ => search_7_6_7_6_checked
  · exact fun _ => search_7_6_7_7_checked

theorem search_7_6_checked :
    check 8 5 (fan 5) (accept targets witnesses 8)
      10 (search_7_6) = true := by
  refine check_succ_of_children (edge := (1, 6)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 5 (fan 5) (search_7_6) {0, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 5 (fan 5) (search_7_6) {1, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 5 (fan 5) (search_7_6) {2, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 5 (fan 5) (search_7_6) {3, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 5 (fan 5) (search_7_6) {4, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 5 (fan 5) (search_7_6) {5, 1, 6}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 5 (fan 5) (search_7_6) {6, 1, 6}) h).elim
  · exact fun _ => search_7_6_7_checked

def search_7_7 : TriangulationSearch.Complex := insert {7, 1, 5} (search_7)

def search_7_7_4 : TriangulationSearch.Complex := insert {4, 2, 3} (search_7_7)

theorem search_7_7_4_checked :
    check 8 5 (fan 5) (accept targets witnesses 8)
      9 (search_7_7_4) = true := by
  decide +kernel

def search_7_7_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_7_7)

theorem search_7_7_6_checked :
    check 8 5 (fan 5) (accept targets witnesses 8)
      9 (search_7_7_6) = true := by
  decide +kernel

def search_7_7_7 : TriangulationSearch.Complex := insert {7, 2, 3} (search_7_7)

theorem search_7_7_7_checked :
    check 8 5 (fan 5) (accept targets witnesses 8)
      9 (search_7_7_7) = true := by
  decide +kernel

theorem search_7_7_checked :
    check 8 5 (fan 5) (accept targets witnesses 8)
      10 (search_7_7) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 5 (fan 5) (search_7_7) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 5 (fan 5) (search_7_7) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 5 (fan 5) (search_7_7) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 5 (fan 5) (search_7_7) {3, 2, 3}) h).elim
  · exact fun _ => search_7_7_4_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 5 (fan 5) (search_7_7) {5, 2, 3}) h).elim
  · exact fun _ => search_7_7_6_checked
  · exact fun _ => search_7_7_7_checked

theorem search_7_checked :
    check 8 5 (fan 5) (accept targets witnesses 8)
      11 (search_7) = true := by
  refine check_succ_of_children (edge := (1, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 5 (fan 5) (search_7) {0, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 5 (fan 5) (search_7) {1, 1, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 5 (fan 5) (search_7) {2, 1, 5}) h).elim
  · exact fun _ => search_7_3_checked
  · exact fun _ => search_7_4_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 8 5 (fan 5) (search_7) {5, 1, 5}) h).elim
  · exact fun _ => search_7_6_checked
  · exact fun _ => search_7_7_checked

end Ununfoldability.Vertex.Minima.TriangulationData.Order8Degree5
