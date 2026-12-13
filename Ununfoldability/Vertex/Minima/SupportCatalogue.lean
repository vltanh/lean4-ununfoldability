module

public import Ununfoldability.Vertex.Minima.Data
public import Ununfoldability.Vertex.Minima.SupplementalData
public import Ununfoldability.Vertex.Minima.CellComplex
public import Ununfoldability.Vertex.Minima.CellCensusCertificate
public import Ununfoldability.Vertex.Minima.CellCode

@[expose] public section

namespace Ununfoldability.Vertex.Minima.SupportCatalogue

def entries : List Entry := Data.catalogue ++ SupplementalData.catalogue

def maps : List CellComplex.Complex :=
  entries.map fun e => CellComplex.ofIncidence e.incidence

def codes : List CellComplex.Code :=
  entries.map fun e => CellComplex.Code.ofIncidence e.incidence

theorem maps_eq_codes : maps = codes.map CellComplex.Code.toComplex := by
  simp only [maps, codes, List.map_map, Function.comp_def, CellComplex.Code.toComplex_ofIncidence]

theorem entries_length : entries.length = 2907 := by
  simp only [entries, List.length_append, Data.catalogue_size, SupplementalData.catalogue_size]

theorem codes_length : codes.length = 2907 := by
  simp only [codes, List.length_map, entries_length]

theorem entries_wellFormed (e : Entry) (he : e ∈ entries) : e.incidence.WellFormed := by
  rcases List.mem_append.mp he with h | h
  · exact Data.catalogue_wellFormed e h
  · exact SupplementalData.catalogue_wellFormed e h

theorem entries_covered (e : Entry) (he : e ∈ entries) : e.Covered := by
  rcases List.mem_append.mp he with h | h
  · exact Data.catalogue_covered e h
  · exact SupplementalData.catalogue_covered e h

theorem represented_entry {C : CellComplex.Complex}
    (h : CellComplex.Represented maps C) :
    ∃ e ∈ entries, CellComplex.Isomorphic C (CellComplex.ofIncidence e.incidence) := by
  obtain ⟨D, hD, hi⟩ := h
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hD
  exact ⟨e, he, hi⟩

end Ununfoldability.Vertex.Minima.SupportCatalogue
