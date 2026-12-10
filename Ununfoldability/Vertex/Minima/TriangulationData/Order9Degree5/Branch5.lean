module

public import Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree5.Witnesses

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree5

open TriangulationSearch

def search_5 : TriangulationSearch.Complex := insert {5, 1, 2} (fan 5)

def search_5_4 : TriangulationSearch.Complex := insert {4, 2, 3} (search_5)

theorem search_5_4_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      12 (search_5_4) = true := by
  decide +kernel

def search_5_5 : TriangulationSearch.Complex := insert {5, 2, 3} (search_5)

theorem search_5_5_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      12 (search_5_5) = true := by
  decide +kernel

def search_5_6 : TriangulationSearch.Complex := insert {6, 2, 3} (search_5)

def search_5_6_6 : TriangulationSearch.Complex := insert {6, 2, 5} (search_5_6)

theorem search_5_6_6_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      11 (search_5_6_6) = true := by
  decide +kernel

theorem search_5_6_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      12 (search_5_6) = true := by
  refine check_succ_of_children (edge := (2, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_5_6) {0, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_5_6) {1, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_5_6) {2, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_5_6) {3, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_5_6) {4, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_5_6) {5, 2, 5}) h).elim
  · exact fun _ => search_5_6_6_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_5_6) {7, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_5_6) {8, 2, 5}) h).elim

def search_5_7 : TriangulationSearch.Complex := insert {7, 2, 3} (search_5)

def search_5_7_7 : TriangulationSearch.Complex := insert {7, 2, 5} (search_5_7)

theorem search_5_7_7_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      11 (search_5_7_7) = true := by
  decide +kernel

theorem search_5_7_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      12 (search_5_7) = true := by
  refine check_succ_of_children (edge := (2, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_5_7) {0, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_5_7) {1, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_5_7) {2, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_5_7) {3, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_5_7) {4, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_5_7) {5, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_5_7) {6, 2, 5}) h).elim
  · exact fun _ => search_5_7_7_checked
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_5_7) {8, 2, 5}) h).elim

def search_5_8 : TriangulationSearch.Complex := insert {8, 2, 3} (search_5)

def search_5_8_8 : TriangulationSearch.Complex := insert {8, 2, 5} (search_5_8)

theorem search_5_8_8_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      11 (search_5_8_8) = true := by
  decide +kernel

theorem search_5_8_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      12 (search_5_8) = true := by
  refine check_succ_of_children (edge := (2, 5)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_5_8) {0, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_5_8) {1, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_5_8) {2, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_5_8) {3, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_5_8) {4, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_5_8) {5, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_5_8) {6, 2, 5}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_5_8) {7, 2, 5}) h).elim
  · exact fun _ => search_5_8_8_checked

theorem search_5_checked :
    check 9 5 (fan 5) (accept targets witnesses 9)
      13 (search_5) = true := by
  refine check_succ_of_children (edge := (2, 3)) (by decide +kernel) ?_
  intro w
  fin_cases w
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_5) {0, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_5) {1, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_5) {2, 2, 3}) h).elim
  · exact fun h => ((by decide +kernel :
      ¬ admissible 9 5 (fan 5) (search_5) {3, 2, 3}) h).elim
  · exact fun _ => search_5_4_checked
  · exact fun _ => search_5_5_checked
  · exact fun _ => search_5_6_checked
  · exact fun _ => search_5_7_checked
  · exact fun _ => search_5_8_checked

end Ununfoldability.Vertex.Minima.TriangulationData.Order9Degree5
