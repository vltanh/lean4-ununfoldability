module

public import Ununfoldability.Vertex.Minima.StrictRefinement
public import Ununfoldability.Vertex.Minima.ResidualData

@[expose] public section

/-! Literal direct trails for all larger-hull strict refinements.
Old small-hull rows are retained by exact selected-model equality.
All kernel computations here are uncompiled proof expressions. -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Ununfoldability.Vertex.Minima.StrictRefinementData

open ResidualData

def residual00_trails : List Trail := [

]

theorem residual00_covered :
    ∀ a ∈ assignmentsFor (strictRefinementTable residual00.incidence residual00.original),
      StrictResidualCovered residual00 residual00_rotations residual00_trails a := by
  decide +kernel

def residual01_trails : List Trail := [
  [⟨0, 0, 7⟩, ⟨3, 7, 6⟩, ⟨5, 6, 8⟩, ⟨6, 8, 2⟩, ⟨1, 2, 1⟩, ⟨2, 1, 4⟩, ⟨4, 4, 1⟩],
  [⟨0, 0, 7⟩, ⟨3, 7, 6⟩, ⟨5, 6, 8⟩, ⟨6, 8, 4⟩, ⟨4, 4, 1⟩, ⟨1, 1, 2⟩, ⟨2, 2, 4⟩],
  [⟨0, 0, 7⟩, ⟨5, 7, 6⟩, ⟨3, 6, 0⟩, ⟨6, 0, 2⟩, ⟨1, 2, 1⟩, ⟨2, 1, 4⟩, ⟨4, 4, 1⟩],
  [⟨0, 0, 7⟩, ⟨5, 7, 6⟩, ⟨3, 6, 0⟩, ⟨6, 0, 4⟩, ⟨4, 4, 1⟩, ⟨1, 1, 2⟩, ⟨2, 2, 4⟩]
]

theorem residual01_covered :
    ∀ a ∈ assignmentsFor (strictRefinementTable residual01.incidence residual01.original),
      StrictResidualCovered residual01 residual01_rotations residual01_trails a := by
  decide +kernel

def residual02_trails : List Trail := [
  [⟨0, 0, 6⟩, ⟨5, 6, 0⟩, ⟨1, 0, 7⟩, ⟨6, 7, 1⟩, ⟨4, 1, 3⟩, ⟨2, 3, 2⟩, ⟨3, 2, 1⟩],
  [⟨0, 0, 7⟩, ⟨1, 7, 0⟩, ⟨5, 0, 6⟩, ⟨6, 6, 1⟩, ⟨4, 1, 3⟩, ⟨2, 3, 2⟩, ⟨3, 2, 1⟩]
]

theorem residual02_covered :
    ∀ a ∈ assignmentsFor (strictRefinementTable residual02.incidence residual02.original),
      StrictResidualCovered residual02 residual02_rotations residual02_trails a := by
  decide +kernel

def residual03_trails : List Trail := [

]

theorem residual03_covered :
    ∀ a ∈ assignmentsFor (strictRefinementTable residual03.incidence residual03.original),
      StrictResidualCovered residual03 residual03_rotations residual03_trails a := by
  decide +kernel

def residual04_trails : List Trail := [
  [⟨0, 0, 7⟩, ⟨1, 7, 0⟩, ⟨4, 0, 8⟩, ⟨6, 8, 5⟩, ⟨3, 5, 2⟩, ⟨2, 2, 3⟩, ⟨5, 3, 4⟩],
  [⟨4, 0, 8⟩, ⟨1, 8, 0⟩, ⟨0, 0, 7⟩, ⟨6, 7, 5⟩, ⟨3, 5, 2⟩, ⟨2, 2, 3⟩, ⟨5, 3, 4⟩]
]

theorem residual04_covered :
    ∀ a ∈ assignmentsFor (strictRefinementTable residual04.incidence residual04.original),
      StrictResidualCovered residual04 residual04_rotations residual04_trails a := by
  decide +kernel

def residual05_trails : List Trail := [

]

theorem residual05_covered :
    ∀ a ∈ assignmentsFor (strictRefinementTable residual05.incidence residual05.original),
      StrictResidualCovered residual05 residual05_rotations residual05_trails a := by
  decide +kernel

def residual06_trails : List Trail := [

]

theorem residual06_covered :
    ∀ a ∈ assignmentsFor (strictRefinementTable residual06.incidence residual06.original),
      StrictResidualCovered residual06 residual06_rotations residual06_trails a := by
  decide +kernel

def residual07_trails : List Trail := [

]

theorem residual07_covered :
    ∀ a ∈ assignmentsFor (strictRefinementTable residual07.incidence residual07.original),
      StrictResidualCovered residual07 residual07_rotations residual07_trails a := by
  decide +kernel

def residual08_trails : List Trail := [

]

theorem residual08_covered :
    ∀ a ∈ assignmentsFor (strictRefinementTable residual08.incidence residual08.original),
      StrictResidualCovered residual08 residual08_rotations residual08_trails a := by
  decide +kernel

def residual09_trails : List Trail := [

]

theorem residual09_covered :
    ∀ a ∈ assignmentsFor (strictRefinementTable residual09.incidence residual09.original),
      StrictResidualCovered residual09 residual09_rotations residual09_trails a := by
  decide +kernel

def residual10_trails : List Trail := [

]

theorem residual10_covered :
    ∀ a ∈ assignmentsFor (strictRefinementTable residual10.incidence residual10.original),
      StrictResidualCovered residual10 residual10_rotations residual10_trails a := by
  decide +kernel

def residual11_trails : List Trail := [

]

theorem residual11_covered :
    ∀ a ∈ assignmentsFor (strictRefinementTable residual11.incidence residual11.original),
      StrictResidualCovered residual11 residual11_rotations residual11_trails a := by
  decide +kernel

def residual12_trails : List Trail := [

]

theorem residual12_covered :
    ∀ a ∈ assignmentsFor (strictRefinementTable residual12.incidence residual12.original),
      StrictResidualCovered residual12 residual12_rotations residual12_trails a := by
  decide +kernel

def residual13_trails : List Trail := [

]

theorem residual13_covered :
    ∀ a ∈ assignmentsFor (strictRefinementTable residual13.incidence residual13.original),
      StrictResidualCovered residual13 residual13_rotations residual13_trails a := by
  decide +kernel

def residual14_trails : List Trail := [
  [⟨0, 0, 7⟩, ⟨5, 7, 8⟩, ⟨2, 8, 0⟩, ⟨6, 0, 2⟩, ⟨1, 2, 4⟩, ⟨3, 4, 1⟩, ⟨4, 1, 4⟩],
  [⟨0, 0, 7⟩, ⟨5, 7, 8⟩, ⟨2, 8, 0⟩, ⟨6, 0, 5⟩, ⟨1, 5, 2⟩, ⟨3, 2, 1⟩, ⟨4, 1, 4⟩],
  [⟨3, 1, 2⟩, ⟨1, 2, 4⟩, ⟨4, 4, 5⟩, ⟨6, 5, 7⟩, ⟨0, 7, 0⟩, ⟨2, 0, 8⟩, ⟨5, 8, 6⟩],
  [⟨3, 1, 4⟩, ⟨4, 4, 5⟩, ⟨1, 5, 2⟩, ⟨6, 2, 7⟩, ⟨0, 7, 0⟩, ⟨2, 0, 8⟩, ⟨5, 8, 6⟩]
]

theorem residual14_covered :
    ∀ a ∈ assignmentsFor (strictRefinementTable residual14.incidence residual14.original),
      StrictResidualCovered residual14 residual14_rotations residual14_trails a := by
  decide +kernel

def residual15_trails : List Trail := [

]

theorem residual15_covered :
    ∀ a ∈ assignmentsFor (strictRefinementTable residual15.incidence residual15.original),
      StrictResidualCovered residual15 residual15_rotations residual15_trails a := by
  decide +kernel

def residual16_trails : List Trail := [

]

theorem residual16_covered :
    ∀ a ∈ assignmentsFor (strictRefinementTable residual16.incidence residual16.original),
      StrictResidualCovered residual16 residual16_rotations residual16_trails a := by
  decide +kernel

def residual17_trails : List Trail := [
  [⟨0, 0, 7⟩, ⟨5, 7, 1⟩, ⟨2, 1, 0⟩, ⟨6, 0, 2⟩, ⟨3, 2, 4⟩, ⟨4, 4, 5⟩, ⟨1, 5, 2⟩],
  [⟨0, 0, 7⟩, ⟨5, 7, 1⟩, ⟨2, 1, 0⟩, ⟨6, 0, 5⟩, ⟨4, 5, 4⟩, ⟨3, 4, 2⟩, ⟨1, 2, 5⟩],
  [⟨0, 0, 8⟩, ⟨2, 8, 1⟩, ⟨5, 1, 7⟩, ⟨6, 7, 2⟩, ⟨3, 2, 4⟩, ⟨4, 4, 5⟩, ⟨1, 5, 2⟩],
  [⟨0, 0, 8⟩, ⟨2, 8, 1⟩, ⟨5, 1, 7⟩, ⟨6, 7, 5⟩, ⟨4, 5, 4⟩, ⟨3, 4, 2⟩, ⟨1, 2, 5⟩]
]

theorem residual17_covered :
    ∀ a ∈ assignmentsFor (strictRefinementTable residual17.incidence residual17.original),
      StrictResidualCovered residual17 residual17_rotations residual17_trails a := by
  decide +kernel

def residual18_trails : List Trail := [

]

theorem residual18_covered :
    ∀ a ∈ assignmentsFor (strictRefinementTable residual18.incidence residual18.original),
      StrictResidualCovered residual18 residual18_rotations residual18_trails a := by
  decide +kernel

def residual19_trails : List Trail := [

]

theorem residual19_covered :
    ∀ a ∈ assignmentsFor (strictRefinementTable residual19.incidence residual19.original),
      StrictResidualCovered residual19 residual19_rotations residual19_trails a := by
  decide +kernel

def residual20_trails : List Trail := [
  [⟨5, 0, 2⟩, ⟨3, 2, 4⟩, ⟨1, 4, 3⟩, ⟨6, 3, 6⟩, ⟨4, 6, 1⟩, ⟨0, 1, 7⟩, ⟨2, 7, 6⟩],
  [⟨5, 0, 3⟩, ⟨1, 3, 2⟩, ⟨3, 2, 4⟩, ⟨6, 4, 6⟩, ⟨4, 6, 1⟩, ⟨0, 1, 7⟩, ⟨2, 7, 6⟩]
]

theorem residual20_covered :
    ∀ a ∈ assignmentsFor (strictRefinementTable residual20.incidence residual20.original),
      StrictResidualCovered residual20 residual20_rotations residual20_trails a := by
  decide +kernel

def residual21_trails : List Trail := [
  [⟨1, 0, 5⟩, ⟨5, 5, 6⟩, ⟨2, 6, 0⟩, ⟨6, 0, 2⟩, ⟨3, 2, 1⟩, ⟨4, 1, 3⟩, ⟨0, 3, 2⟩],
  [⟨1, 0, 5⟩, ⟨5, 5, 6⟩, ⟨2, 6, 0⟩, ⟨6, 0, 3⟩, ⟨4, 3, 1⟩, ⟨3, 1, 2⟩, ⟨0, 2, 3⟩]
]

theorem residual21_covered :
    ∀ a ∈ assignmentsFor (strictRefinementTable residual21.incidence residual21.original),
      StrictResidualCovered residual21 residual21_rotations residual21_trails a := by
  decide +kernel

def residual22_trails : List Trail := [

]

theorem residual22_covered :
    ∀ a ∈ assignmentsFor (strictRefinementTable residual22.incidence residual22.original),
      StrictResidualCovered residual22 residual22_rotations residual22_trails a := by
  decide +kernel

def residual23_trails : List Trail := [

]

theorem residual23_covered :
    ∀ a ∈ assignmentsFor (strictRefinementTable residual23.incidence residual23.original),
      StrictResidualCovered residual23 residual23_rotations residual23_trails a := by
  decide +kernel

def residual24_trails : List Trail := [

]

theorem residual24_covered :
    ∀ a ∈ assignmentsFor (strictRefinementTable residual24.incidence residual24.original),
      StrictResidualCovered residual24 residual24_rotations residual24_trails a := by
  decide +kernel

def residual25_trails : List Trail := [

]

theorem residual25_covered :
    ∀ a ∈ assignmentsFor (strictRefinementTable residual25.incidence residual25.original),
      StrictResidualCovered residual25 residual25_rotations residual25_trails a := by
  decide +kernel

def residual26_trails : List Trail := [

]

theorem residual26_covered :
    ∀ a ∈ assignmentsFor (strictRefinementTable residual26.incidence residual26.original),
      StrictResidualCovered residual26 residual26_rotations residual26_trails a := by
  decide +kernel

def residual27_trails : List Trail := [

]

theorem residual27_covered :
    ∀ a ∈ assignmentsFor (strictRefinementTable residual27.incidence residual27.original),
      StrictResidualCovered residual27 residual27_rotations residual27_trails a := by
  decide +kernel

def residual28_trails : List Trail := [

]

theorem residual28_covered :
    ∀ a ∈ assignmentsFor (strictRefinementTable residual28.incidence residual28.original),
      StrictResidualCovered residual28 residual28_rotations residual28_trails a := by
  decide +kernel

def trails : List (List Trail) := [residual00_trails, residual01_trails, residual02_trails, residual03_trails, residual04_trails, residual05_trails, residual06_trails, residual07_trails, residual08_trails, residual09_trails, residual10_trails, residual11_trails, residual12_trails, residual13_trails, residual14_trails, residual15_trails, residual16_trails, residual17_trails, residual18_trails, residual19_trails, residual20_trails, residual21_trails, residual22_trails, residual23_trails, residual24_trails, residual25_trails, residual26_trails, residual27_trails, residual28_trails]

def rotations : List VertexRotations := [residual00_rotations, residual01_rotations, residual02_rotations, residual03_rotations, residual04_rotations, residual05_rotations, residual06_rotations, residual07_rotations, residual08_rotations, residual09_rotations, residual10_rotations, residual11_rotations, residual12_rotations, residual13_rotations, residual14_rotations, residual15_rotations, residual16_rotations, residual17_rotations, residual18_rotations, residual19_rotations, residual20_rotations, residual21_rotations, residual22_rotations, residual23_rotations, residual24_rotations, residual25_rotations, residual26_rotations, residual27_rotations, residual28_rotations]

theorem all_covered (i : Fin 29)
    (a : Assignment)
    (ha : a ∈ assignmentsFor (strictRefinementTable
      (ResidualData.entries.getD i.val default).incidence
      (ResidualData.entries.getD i.val default).original)) :
    StrictResidualCovered (ResidualData.entries.getD i.val default)
      (rotations.getD i.val []) (trails.getD i.val []) a := by
  fin_cases i
  · exact residual00_covered a ha
  · exact residual01_covered a ha
  · exact residual02_covered a ha
  · exact residual03_covered a ha
  · exact residual04_covered a ha
  · exact residual05_covered a ha
  · exact residual06_covered a ha
  · exact residual07_covered a ha
  · exact residual08_covered a ha
  · exact residual09_covered a ha
  · exact residual10_covered a ha
  · exact residual11_covered a ha
  · exact residual12_covered a ha
  · exact residual13_covered a ha
  · exact residual14_covered a ha
  · exact residual15_covered a ha
  · exact residual16_covered a ha
  · exact residual17_covered a ha
  · exact residual18_covered a ha
  · exact residual19_covered a ha
  · exact residual20_covered a ha
  · exact residual21_covered a ha
  · exact residual22_covered a ha
  · exact residual23_covered a ha
  · exact residual24_covered a ha
  · exact residual25_covered a ha
  · exact residual26_covered a ha
  · exact residual27_covered a ha
  · exact residual28_covered a ha

end Ununfoldability.Vertex.Minima.StrictRefinementData
