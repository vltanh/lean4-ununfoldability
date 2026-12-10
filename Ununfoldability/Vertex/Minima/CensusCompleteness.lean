module

public import Ununfoldability.Vertex.Minima.NormalizedStar
public import Ununfoldability.Vertex.Minima.FanDeletionPath
public import Ununfoldability.Vertex.Minima.CellCensusData
public import Ununfoldability.Vertex.Minima.CellCensusData.Support

@[expose] public section

noncomputable section

/-! Complete original-cell census through nine vertices. The proof
triangulates the original cycles combinatorially, normalizes a maximal
vertex star, applies the complete triangle-extension search, then deletes
the added diagonals. Every finite transition preserves full face boundary
codes. No graph-census or flip-connectivity premise is assumed.
Uncompiled draft. -/

namespace Ununfoldability.Vertex.Minima

theorem incidence_cell_census {g : Incidence}
    (hw : g.WellFormed) (h9 : g.vertices ≤ 9) (hc : ThreeConnected g)
    {rotations : VertexRotations} (hr : IsRotationSystem g rotations) :
    CellComplex.Represented SupportCatalogue.maps (CellComplex.ofIncidence g) := by
  have htriangles := TriangulationSearch.fan_cell_represented hw h9 hc hr
  have hmerged := CellComplex.represented_of_deletion_path CellCensusData.deletion_closed
    htriangles (FanTriangulation.deletion_path hw h9 hc)
  exact hmerged.transfer CellCensusData.Support.represented

theorem surface_cell_census (S : PolyhedralSurface) (h9 : S.incidence.vertices ≤ 9) :
    ∃ e ∈ SupportCatalogue.entries,
      CellComplex.Isomorphic (CellComplex.ofIncidence S.incidence)
        (CellComplex.ofIncidence e.incidence) :=
  SupportCatalogue.represented_entry
    (incidence_cell_census S.incidence_wellFormed h9 S.graph_threeConnected S.rotations_valid)

end Ununfoldability.Vertex.Minima

end
