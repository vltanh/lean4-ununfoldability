# An elementary classification of seven-vertex sphere triangulations

This classifies simple maximal planar graphs up to embedded isomorphism. By planar duality, it also classifies cubic polyhedral maps with seven faces. The proof is elementary and is not a novelty claim.

## Statement

There are exactly five types. Their sorted vertex-degree sequences distinguish them:

| Type | Construction | Degree sequence |
|---|---|---|
| A | Stack in a (5,5,3) face of K2 joined to P4 | 6,6,4,4,4,3,3 |
| B | Stack in a (5,4,3) face of K2 joined to P4 | 6,5,5,4,4,3,3 |
| C | Stack in a (5,4,4) face of K2 joined to P4 | 6,5,5,5,3,3,3 |
| D | Stack in any face of the octahedron | 5,5,5,4,4,4,3 |
| E | Pentagonal bipyramid | 5,5,4,4,4,4,4 |

Here stacking in a triangular face adds one new vertex joined to its three corners, replacing that face by three triangles. The join K2 + P4 has two adjacent universal vertices a,b and a four-vertex path x1-x2-x3-x4; each a,b is adjacent to every xi.

## Step 1: The six-vertex classification

A sphere triangulation with n vertices has 3n−6 edges, minimum degree at least three, and total degree 6n−12.

For n=5 it is K5 minus one edge, the triangular bipyramid. Its six faces form one orbit under its graph automorphisms.

Now let n=6. If there is a degree-three vertex, deleting it and its three incident faces restores a triangular face and produces the unique five-vertex triangulation. Conversely the original graph is obtained by stacking in a face of the triangular bipyramid. Since all such faces are equivalent, this gives one type, K2 + P4, with degrees 5,5,4,4,3,3.

If every degree is at least four, the total degree 24 forces every degree to be four. The complement in K6 is consequently a perfect matching, so the graph is the octahedral graph. This gives exactly two six-vertex types.

## Step 2: Seven vertices with a degree-three vertex

Delete that vertex. The resulting graph is one of the two six-vertex types, and the original graph is recovered by stacking in one of its faces.

All eight octahedral faces are equivalent, giving type D.

In K2 + P4 the faces are

\[
abx_1,\ abx_4,\quad
ax_ix_{i+1},\ bx_ix_{i+1}\quad(i=1,2,3).
\]

Swapping a,b and reversing the path produce precisely three face orbits:

- the two end faces abx1, abx4, of degree type (5,5,3);
- the four faces using an end edge of P4, of degree type (5,4,3);
- the two faces using the middle edge of P4, of degree type (5,4,4).

Stacking produces A,B,C. Each has the degree sequence displayed above, so these three graphs and D are pairwise nonisomorphic.

## Step 3: Seven vertices with minimum degree four

The total degree is 30, so a degree-four vertex v exists. Write its neighbors in cyclic order as a,p,b,q. Deleting the open star of v leaves one quadrilateral face bounded by this cycle. At least one of its two diagonals is absent: if both were already present, they would connect alternating boundary vertices through the complementary disk and cross. Relabel so that ab is absent and add ab. The resulting graph T is a six-vertex sphere triangulation.

Relative to T, reconstructing the original graph removes ab and inserts v joined to a,p,b,q. The degrees of a,b are unchanged, those of p,q increase by one, and the other degrees are unchanged.

If T is the octahedron, the two vertices p,q opposite the edge ab in its incident faces are an opposite octahedral pair and hence nonadjacent. The reconstructed graph has p,q of degree five, all other vertices of degree four, and p,q remain nonadjacent.

If T is K2 + P4, its degree-three vertices are exactly the path endpoints x1,x4. Because the reconstructed graph has minimum degree four, these two vertices must be p,q: they are the only vertices whose degrees increase. Their common neighbors are exactly the two universal vertices, so a,b must be those universal vertices. Deleting ab again produces two nonadjacent degree-five vertices, with every other vertex of degree four.

In either case, each of the two nonadjacent degree-five vertices is adjacent to all five remaining vertices. Each remaining vertex has exactly two neighbors among those five. Their induced graph is therefore a simple two-regular graph on five vertices, necessarily a five-cycle. The entire graph is the pentagonal bipyramid, type E.

The five constructions exist, the first four exhaust all graphs with a degree-three vertex, and E is the only remaining case. This proves the classification.

## Application and scope

For a cubic topologically convex polyhedron with F=7, Euler's formula gives V=10 and E=15. Its dual is a seven-vertex simple sphere triangulation. The five rows therefore give every cubic seven-face incidence type, and their degree sequences become the face-size multisets of the original polyhedron.

The classification alone says nothing about geometric realizability with specified face angles or about unfoldability. Those require separate arguments or certificates.
