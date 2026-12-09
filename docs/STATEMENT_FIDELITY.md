# Statement fidelity and the Euclidean bridge

The [Challenge](../Palomar/Challenge.lean) states the obstruction for the integer-coordinate pyramid and the positive real family. The [manuscript](paper/main.pdf) gives the geometric argument and relates the model to conventional unfoldings.

## Coordinates and face interiors

The original vertices are

$$
A=(0,0,0),\quad B=(35,0,0),\quad C=(29,1,0),\quad
D=(100,7,0),\quad P=(37,1,3).
$$

The original faces are the quadrilateral `ABCD` and the triangles `PAB`, `PBC`, `PCD`, and `PDA`. For $t>0$, `vertex3 t` maps $(x,y,z)$ to $(x,ty,tz)$. A normalized planar point $(X,Y)$ represents $(X,tY)$, with squared distance $\Delta X^2+r\Delta Y^2$ for $r=t^2$. Scaling a longitudinal stretch of factor $n\ge1$ uniformly by $1/n$ gives $t=1/n$. The endpoint $r=0$ belongs to the interval check, and the physical statement requires $r>0$.

The triangles `ABC` and `ACD` are two subsets of the intact base. A strict interior witness in either test triangle belongs to the strict interior of the base. The test compares triangles assigned to different original faces, and the dual graph uses only original edges. [Model and face data](../Ununfoldability/Edge/Definitions.lean)

## Rigid placements and canonical development

| Predicate | Meaning |
| --- | --- |
| `RigidEdgeUnfoldable r` | A rooted dual tree and real planar copies of its faces satisfying the hinge, length, and outward-side conditions, with disjoint tested interiors |
| `EdgeUnfoldable r` | A rooted dual tree whose canonical coordinate development has disjoint tested interiors |

A rigid placement fixes the base in its reference position, glues the shared endpoints at each retained hinge, and gives each child triangle its original squared lengths and a strict right-side placement relative to the oriented parent edge. Unused slots in a face's vertex function are zero.

The geometry proves that a strict determinant witness is in the interior of a filled triangle, and that positive vertical rescaling preserves these witnesses. It also proves that the fixed endpoints, two remaining distances, and strict side uniquely determine the third vertex. The Gram identity gives its signed square-root formula. Induction along the parent tree then proves `rigidTreeNet_eq_develop`, so the canonical certificate implies the obstruction for free rigid placements. [Geometric lemmas](../Ununfoldability/Edge/Geometry.lean) · [Tree bridge](../Ununfoldability/Edge/Bridge.lean)

## Conventional unfoldings

A conventional nonoverlapping edge unfolding of this pyramid yields a rigid tree placement by the following geometric reduction.

1. Keep a spanning tree of the connected face-adjacency graph. Cutting the other hinges keeps the same rigid planar face copies.
2. Fix the base by a common planar isometry and express all face copies in normalized coordinates.
3. Use the one-sided interior neighborhood of each face at an interior point of a retained edge. Disjoint interiors force the incident neighborhoods to lie on opposite sides. This gives the strict outward-side condition with the stated boundary orientations.

The reduction, embeddedness of the solids, sharp minima, perturbation stability, and the vertex results are proved mathematically in the manuscript and its supplements. The Lean declarations start with the explicit rigid tree predicate.

## Proof methods

The manuscript derives a short list of retained-hinge possibilities from angle bounds and uses a moving point to witness overlap. The Lean proof enumerates the rooted dual spanning trees and checks a closed rational interval cover, with a rational overlap witness for each tree in each cell. The rational enclosures and strict sign tests are justified over the reals. [Direct proof](../paper/pyramid.pdf) · [Certificate soundness](../Ununfoldability/Edge/Cells.lean)
