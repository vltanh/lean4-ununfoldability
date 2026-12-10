module

public import Ununfoldability.Vertex.Minima.IncidenceData
public import Ununfoldability.Vertex.Minima.SupplementalData
public import Ununfoldability.Vertex.Minima.CellComplex
public import Ununfoldability.Vertex.Minima.CellCensusCertificate

@[expose] public section

namespace Ununfoldability.Vertex.Minima.SupportCatalogue

def entries : List Entry := Data.catalogue ++ SupplementalData.catalogue

def maps : List CellComplex.Complex :=
  entries.map fun e => CellComplex.ofIncidence e.incidence

theorem entries_length : entries.length = 2907 := by
  simp only [entries, List.length_append, Data.catalogue_size, SupplementalData.catalogue_size]

theorem entries_wellFormed (e : Entry) (he : e ∈ entries) : e.incidence.WellFormed := by
  rcases List.mem_append.mp he with h | h
  · exact IncidenceData.catalogue_wellFormed e h
  · exact SupplementalData.catalogue_wellFormed e h

theorem entries_checked (e : Entry) (he : e ∈ entries) : checkTreeEntry e = true := by
  rcases List.mem_append.mp he with h | h
  · exact Data.catalogue_checked e h
  · exact SupplementalData.catalogue_checked e h

theorem entries_noncrossing (e : Entry) (he : e ∈ entries) :
    ∃ rotations, checkNoncrossingWitnesses e.incidence rotations e.trails = true := by
  rcases List.mem_append.mp he with h | h
  · exact Data.catalogue_noncrossing e h
  · exact SupplementalData.catalogue_noncrossing e h

theorem represented_entry {C : CellComplex.Complex}
    (h : CellComplex.Represented maps C) :
    ∃ e ∈ entries, CellComplex.Isomorphic C (CellComplex.ofIncidence e.incidence) := by
  obtain ⟨D, hD, hi⟩ := h
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hD
  exact ⟨e, he, hi⟩

end Ununfoldability.Vertex.Minima.SupportCatalogue
