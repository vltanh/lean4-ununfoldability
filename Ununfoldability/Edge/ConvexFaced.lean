module

public import Ununfoldability.Edge.ConvexFaced.Model
public import Ununfoldability.Edge.ConvexFaced.AngleBudget
public import Ununfoldability.Edge.ConvexFaced.MantleSupportChoice
public import Ununfoldability.Edge.ConvexFaced.HalfPlaneGluing
public import Ununfoldability.Edge.ConvexFaced.BipyramidTrees
public import Ununfoldability.Edge.ConvexFaced.EightFaceTrees
public import Ununfoldability.Edge.ConvexFaced.SevenVertexTrees
public import Ununfoldability.Edge.ConvexFaced.SevenVertexAngles
public import Ununfoldability.Edge.ConvexFaced.CornerConeOverlap
public import Ununfoldability.Edge.ConvexFaced.PolarFanOverlap

/-!
# Convex-faced edge-unfolding research

Generic edge layouts, the spanning-tree reduction, the local angle budget,
the complete arithmetic choice of two supported mantle edges, the 27 explicit
bipyramid cut trees, the actual half-plane gluing lemma, and the two exact
finite connected-graph obstructions for the new `(8,14,8)` and `(7,13,8)`
integer examples. The seven-vertex angle module derives all fourteen corner
bounds from the actual integer spatial coordinates and obtains an excessive
consecutive sector in every connected retained original dual graph.
The corner-cone lemma turns concrete strict determinant inequalities into
an actual common interior point of two convex planar regions.
The polar-fan module derives that overlap from excessive angle in coherent
three- and four-face placements.
Constructing all geometric hypotheses from a spatial triangular bipyramid,
and the actual new surfaces and their rigid-placement overlap bridges,
remain outside the current Lean draft. This module does
not assert a sharp global minimum or a complete actual-surface theorem for
any of these convex-faced counterexamples. All new Lean
declarations remain uncompiled drafts.
-/
