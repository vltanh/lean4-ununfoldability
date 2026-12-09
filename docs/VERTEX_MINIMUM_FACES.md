# Seven faces are necessary and sufficient

**Pen-and-paper research draft.** All original faces remain intact.

## Theorem

Every embedded, topologically convex polyhedron with at most six faces
has a nonoverlapping vertex unfolding. The explicit ten-vertex, seven-face
example therefore gives

\[
\boxed{F_{\min}=7.}
\]

The separate vertex and edge questions remain open, with

\[
\boxed{7\le V_{\min}\le10,\qquad12\le E_{\min}\le15.}
\]

## Exhaustive six-face classification

The [basic small-case proof](VERTEX_SMALL_CASES.md) already covers
\(V\le6\) and \(F\le5\). Consider \(F=6\). The dual is a simple,
3-connected planar graph on six vertices, with nine to twelve edges.

Complete the dual to a maximal planar graph without adding vertices.
There are exactly two such six-vertex triangulations. If there is no
degree-three vertex, the average degree four forces all degrees to be four;
the complement is a perfect matching, giving the octahedron. Otherwise,
deleting a degree-three vertex gives the unique five-vertex triangulation,
the triangular bipyramid. Its faces are equivalent, so reinsertion yields
the unique other type, a tetrahedron stacked twice.

For an explicit deletion check, write the latter as \(K_4\) on \(1,2,3,4\),
with vertex \(5\) adjacent to \(1,2,3\) and vertex \(6\) adjacent to \(1,2,4\).
Its degrees are \(5,5,4,4,3,3\).

For eleven edges, remove one edge while preserving 3-connectivity.
All octahedral edges are equivalent, giving degree sequence
\((4,4,4,4,3,3)\). In the stacked graph, edges incident to \(5\) or \(6\)
cannot be removed. Removing \(12\) gives the octahedral deletion type;
removing any of \(13,14,23,24\) gives type \((5,4,4,3,3,3)\).
Removing \(34\) creates the 2-vertex cut \(\{1,2\}\), so is excluded.

For ten edges, remove one more edge from those valid eleven-edge types.
This is exhaustive because adding an edge cannot destroy 3-connectivity.
From the first type, eligible deletions join degree-four vertices; one
orbit creates a 2-cut and the other gives \((4,4,3,3,3,3)\).
From the stacked graph with \(13\) removed, the eligible edges are \(12,14,24\).
Removing \(14\) gives a pentagonal pyramid; the other two give the same
\((4,4,3,3,3,3)\) type.

That last type is unique. Its two degree-four vertices must be adjacent:
otherwise the other four induce a matching, giving a 2-cut. If they miss
the same remaining vertex, the graph contains \(K_{3,3}\). Otherwise the
other four induce a path of length three, determining the graph uniquely.

For nine edges the graph is cubic. Its complement is a simple 2-regular
graph on six vertices, hence a six-cycle or two triangles. The latter gives
the nonplanar \(K_{3,3}\); the former gives the triangular prism.

Thus there are exactly seven six-face incidence types:

| Vertices | Face sizes | Positive argument |
| --- | --- | --- |
| 5 | \(3,3,3,3,3,3\) | All triangular |
| 6 | \(5,3,3,3,3,3\) | One nontriangular face |
| 6 | \(4,4,3,3,3,3\) | Two nontriangular faces |
| 7 | \(4,4,4,4,3,3\) | Four-quadrilateral strip construction |
| 7 | \(5,4,4,3,3,3\) | Pentagon-terminal strip construction |
| 8 | \(4,4,4,4,4,4\) | Cube strip construction |
| 8 | \(5,5,4,4,3,3\) | Twice-truncated tetrahedron construction |

A putative seven-vertex type with two pentagons and four triangles is
invalid: its dual has two universal vertices whose deletion disconnects
the other four. Equivalently, its pentagons meet in an edge and another vertex.

## Unfold all seven types

The first three rows follow from the
[two-exceptional-face theorem](VERTEX_LOWER_BOUNDS.md).

The [six-face strip note](VERTEX_STRENGTHEN_LOWER.md) proves the next three
rows. It prints every small-case path and all 79 cube symmetry
representatives, together with their paths and the arithmetic proving
exhaustiveness.

The [twice-truncated tetrahedron note](VERTEX_DOUBLE_TRUNCATION.md) proves
the last row. Its explicit support-pair models and decision table cover
every geometrically possible case. The sole normalized exception would
leave only two possible convex-hull vertices of a three-dimensional solid,
so cannot occur.

In every case, intact polygons occupy successive disjoint strips joined
at the selected original vertices. The paths have distinct hinge labels,
which ensures noncrossing cyclic connections. Every face appears exactly once.

This proves vertex unfoldability for all \(F\le6\). The
[seven-face construction](VERTEX_SEVEN_FACES.md) proves the matching upper
bound. The previously established \(V\ge7\), and Euler's formula
\(E=V+F-2\), give the stated remaining intervals for vertices and edges.

## Verification scope

The final argument includes the exhaustive reduction and the complete
finite certificates. Their entries are checked from the displayed polygon
cycles and supporting vertex pairs. No script, numerical sampling,
external solver, or unprinted data is a proof premise.

Computation was used to discover paths and independently audit the printed
tables. No Lean formalization is claimed.

