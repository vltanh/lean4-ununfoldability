# Vertex unfoldings of convex quadrangulations

This pen-and-paper note proves two positive theorems for unbounded classes
of convex-faced polyhedral surfaces. It also gives an exact strip unfolding of
a thirteen-face convex refinement of the earlier seven-face example.
The unrestricted question for arbitrary convex original faces remains
unresolved here. No Lean formalization or computational premise is used.

## 1. Main results and conventions

**Theorem 1 (parallelogram-faced surfaces).** Let \(S\) be a finite embedded polyhedral surface homeomorphic
to a sphere or torus. Suppose its original faces are nondegenerate
parallelograms forming a simple quadrangular cell decomposition. Then
\(S\) has a vertex unfolding preserving every original face, using only
rotations and translations of the faces. Their interiors are disjoint.
If independent reflections at vertex hinges are also allowed, the unfolding
can be arranged as a chain in which consecutive faces meet exactly at
their selected original hinge, and nonconsecutive faces are disjoint.

The spherical conclusion includes topologically convex polyhedra with
parallelogram faces; geometric convexity of the whole surface is unnecessary.
The torus conclusion is an extension beyond the topologically convex class.
No bound is imposed on the number of faces or their aspect ratios.

**Theorem 2 (diagonal parity criterion).** Let \(S\) be a connected closed
embedded polyhedral surface of any genus. Suppose its original faces are
positive-area convex quadrilaterals with four distinct cyclically listed
vertices, and its vertex-edge graph is bipartite. If one bipartition class
contains at most two vertices of odd degree, then \(S\) has a vertex
unfolding preserving every original face, using rotations and translations
only. If every face has four actual extreme vertices, consecutive faces
can meet only at the selected hinge, with all nonconsecutive faces disjoint.

Flat marked corners are permitted in the disjoint-interior conclusion of
Theorem 2. The strict-contact refinement assumes genuine four-corner
quadrilaterals. On a sphere, quadrangulations are automatically bipartite;
on surfaces of positive genus, bipartiteness is an additional hypothesis.

A vertex unfolding places intact faces isometrically in the plane and
retains a connected set of original vertex or edge connections. Face
interiors must be disjoint, and connections at copies of an original vertex
must be noncrossing in its cyclic neighborhood. In the positive construction,
independent reflections are used only for the optional stronger conclusion
of Theorem 1 excluding unintended boundary contacts. All constructions
retain pairwise vertex hinges. Theorem 1 uses distinct original hinge
labels; Theorem 2 permits repeated labels and constructs a noncrossing
local pairing explicitly. Unselected copies of original vertices need not
coincide.

A simple quadrangular cell decomposition has a simple embedded graph and
four distinct vertices on each facial boundary. These conditions hold for
the usual embedded polyhedral cell complexes with genuine parallelogram
faces. The specified input faces remain intact throughout the unfolding.

Theorem 1 combines two published graph theorems with elementary support
geometry. Its spherical argument uses Sanders [1]; its toroidal argument
uses Fujisawa, Nakamoto, and Ozeki [2]. Theorem 2 instead uses a connected
diagonal graph and a noncrossing Euler trail, proved below. These are
geometric consequences of established graph and unfolding methods;
publication priority has not been established.

## 2. Weak support pairs and strips

Distinct vertices \(a,b\) of a convex polygon \(K\) are **weakly
antipodal** if a nonzero linear functional \(\ell\) attains its minimum
at \(a\) and maximum at \(b\). Other points may share either extremum.
The width \(\ell(b)-\ell(a)\) is positive because \(K\) has positive
area. If both extrema are unique, call the pair strict.

**Strip lemma.** Suppose the original faces admit a path

\[
v_0,f_1,v_1,f_2,\ldots,v_{F-1},f_F,v_F
\]

that visits every face exactly once. Require that the two indicated
vertices of each face are distinct and weakly antipodal, and that the
selected pairings of incident face corners at each original vertex are
noncrossing in cyclic order. Then the faces have a nonoverlapping vertex
unfolding. Distinct retained hinge labels are a sufficient special case
of the noncrossing requirement.

**Proof.** For each face choose the indicated functional, rotate its plane
so this functional increases horizontally, and place it in its vertical
support strip. Translate successive faces until their selected hinges
coincide. Each face then lies between the right support line of its
predecessor and the left support line of its successor. Strip widths are
positive, so face interiors are disjoint and nonconsecutive faces are
disjoint. The noncrossing pairings ensure topological compatibility.
The common support line may contain an accidental boundary contact, which
does not create an interior overlap. If every selected pair is strict,
each shared support line meets its two faces only at the intended hinge.
No reflection is needed for this strict-contact conclusion. \(\square\)

**Quadrilateral diagonal lemma.** Opposite corners of every positive-area
convex quadrilateral are weakly antipodal; if all four corners are extreme
vertices, the pair is strict.

For cyclic vertices \(A,B,C,D\), choose a nonzero linear functional
constant on the line \(BD\). Convexity places \(A,C\) in opposite closed
halfplanes of that line. After choosing its sign, the functional satisfies

\[
\ell(A)\le\ell(B)=\ell(D)\le\ell(C),\qquad \ell(A)<\ell(C).
\]

Positive area gives the strict outer inequality. When all corners are
extreme, both inner inequalities are strict because the diagonals cross
in their relative interiors. Relabeling proves the other diagonal case.

**Parallelogram lemma.** Every pair of distinct corners of a nondegenerate
parallelogram is weakly antipodal. Opposite corners can be strict extrema.

Write its corners as \(0,a,a+b,b\), where \(a,b\) are linearly
independent. The functional specified by \(\ell(a)=\ell(b)=1\) has
unique minimum at \(0\) and unique maximum at \(a+b\). For the adjacent
pair \(0,a\), use \(\ell(a)=1,\ell(b)=0\). The other pairs follow
by relabeling.

For a chain of parallelograms, accidental boundary contacts can also be
removed. With adjacent ports, a supporting line meets a face in a side
extending from its selected corner in one vertical direction. Reflect the
next face across the horizontal line through its incoming hinge, if
necessary, so its incoming support side extends in the opposite direction
from the preceding face's outgoing support side. The common support
segments then meet only at the hinge. This choice can be made successively
along the chain. With opposite ports choose strict supports, which need no
adjustment. Thus the stronger contact conclusion in Theorem 1 holds.

## 3. Every spherical quadrangulation has the required face path

Let \(Q\) be a simple quadrangulation of the sphere, with \(V\) vertices,
\(E\) edges, and \(F\) faces. Counting face-edge incidences and applying
Euler's formula gives

\[
4F=2E,\qquad V-E+F=2,\qquad V=F+2. \tag{1}
\]

The graph \(Q\) is bipartite: every facial cycle has even length, and on
the sphere every cycle is a sum modulo two of facial boundaries.

Insert a center \(c_f\) in each face and join it to all four corners,
retaining every original edge. Call the resulting plane triangulation
\(H\). This is an auxiliary graph, not a subdivision of the input faces
for unfolding: no face-interior cuts are introduced. It has no nonfacial
three-cycle. Indeed, face centers are
independent, an all-original triangle is excluded by bipartiteness, and
two corners adjacent to the same center can be joined by an original edge
only if they are consecutive on that quadrilateral. Opposite corners have
the same bipartition color. Therefore every triangle in \(H\) is one of
the four newly created triangles in a face.

A simple plane triangulation with at least five vertices is 4-connected
exactly when it has no separating triangle. Here \(H\) has at least six
vertices, so it is 4-connected.

Sanders [1] proves that in any 4-connected planar graph there is a
Hamiltonian path between any specified vertices \(x,y\) containing any
specified edge other than \(xy\). Consequently, there is a Hamiltonian
cycle through any two specified distinct edges: choose the endpoints of
one as \(x,y\), take the path through the other, and add \(xy\).

Choose two distinct original edges \(uw,wv\) incident to one original
vertex \(w\). Apply this cycle theorem to \(H\), prescribing those
edges. Every face center has two incident cycle edges, and no two centers
are adjacent. Thus exactly \(2F\) cycle edges join an original vertex to
a center. The Hamiltonian cycle has \(V+F\) edges altogether, so exactly

\[
(V+F)-2F=V-F=2
\]

cycle edges join two original vertices. They must be the prescribed pair
\(uw,wv\). Delete \(w\) and its two cycle edges. The remaining path
alternates between original vertices and face centers:

\[
u,c_{f_1},v_1,c_{f_2},\ldots,v_{F-1},c_{f_F},v.
\]

It visits each face center once and every original vertex except \(w\)
once. Read each center as its corresponding face. Every face has two
distinct ports, and all retained hinge labels are distinct. The
parallelogram and strip lemmas finish the spherical case. \(\square\)

The argument is also a purely combinatorial theorem about every simple
spherical quadrangulation, independently of any geometric realization.
It permits any chosen two-edge original path \(u,w,v\) to specify the
omitted vertex and the two endpoints of the resulting incidence path.

## 4. The torus case

The **radial graph** of a cellularly embedded graph has one vertex for each
original vertex, one vertex for each original face, and an edge for each
vertex-face incidence. A vertex-face curve is a simple closed curve
visiting every vertex and every face exactly once while crossing no
original edge transversely.

Fujisawa, Nakamoto, and Ozeki [2, Theorem 8] prove that every quadrangular
map on the torus with no contractible 2-cycle admits a vertex-face curve.
Their Proposition 7 identifies this condition with Hamiltonicity of the
radial graph. The statement does not require the quadrangulation itself
to be bipartite. A simple quadrangulation has no 2-cycle and satisfies the
hypothesis.

Consequently its radial graph has an alternating Hamiltonian cycle through
all original vertices and all face centers. Cut this cycle at one original
vertex \(w\), replacing that occurrence by two unconnected terminal
copies. The resulting face path visits all faces once. Each face has two
distinct ports, and every retained internal hinge uses a different original
vertex. Euler's formula on the torus gives \(V=F\), consistent with this
alternating cycle. The same parallelogram strip construction proves the
toroidal case. \(\square\)

This graph theorem concerns genus one. The next argument gives a
conditional result in every genus instead.

## 5. A noncrossing diagonal trail in every genus

We prove Theorem 2. Let \(B,W\) be the two color classes of the original
quadrangulation, choosing \(B\) to contain at most two odd-degree vertices.
Each face has exactly two \(B\)-corners. Form a multigraph \(D_B\) on
the vertices of \(B\), with one edge per face joining those two corners.
Draw this edge as an auxiliary arc through the face interior. This is
purely a graph construction and introduces no face-interior cuts. An
interior arc is used even when the straight diagonal lies along a boundary
containing a flat marked corner.

The graph \(D_B\) is connected. Around a white vertex \(w\), its black
neighbors occur in a cyclic order, and each consecutive pair is joined
by the black diagonal of their intervening face. Thus all black neighbors
of \(w\) lie in one component of \(D_B\). Replace successive two-edge
steps through white vertices in a path of the connected original graph
by these diagonal paths. Every two black vertices are thereby connected.

Because the surface is closed, the number of faces incident to a vertex
equals its original degree. Hence

\[
\deg_{D_B}(b)=\deg_S(b)\qquad(b\in B).
\]

The diagonal graph therefore has either zero or two odd-degree vertices.
We need an Euler trail whose transitions do not cross in the cyclic
neighborhood of any original vertex. The following elementary construction
supplies one on a surface of any genus.

**Noncrossing Euler lemma.** A connected graph embedded on a surface, with
zero or two odd-degree vertices, has a noncrossing Euler circuit or trail,
where repeated visits to a vertex may use different copies of that vertex.

**Proof.** At each even-degree vertex, pair consecutive incident halfedges
in cyclic order. At each odd-degree vertex, leave one halfedge unpaired
and pair the others consecutively. Every local pairing is noncrossing.
Following edges and these transitions decomposes all edges into circuits
and, when there are two odd vertices, one open trail.

If there is more than one component in this decomposition, connectedness
of the original graph gives a vertex shared by two components. Around that
vertex choose two consecutive halfedges \(h,k\) belonging to different
components. If they are paired with \(h',k'\), respectively, replace

\[
\{h,h'\},\{k,k'\}\quad\hbox{by}\quad
\{h,k\},\{h',k'\}.
\]

This merges the two components. It preserves noncrossing: \(h,k\) are
consecutive, and a chord crossing the new pair \(h',k'\) would have
crossed one of the two old pairs. If \(h\) is an unpaired endpoint and
\(k\) is paired with \(k'\), instead pair \(h,k\) and leave \(k'\)
unpaired. This joins a circuit to the open trail and is again noncrossing.
Two unpaired halfedges cannot belong to different components, since there
are only two unpaired halfedges in total and they are the endpoints of
the same open trail. Each switch reduces the number of components by one,
so the process terminates with one noncrossing Euler circuit or trail.
Only cyclic neighborhoods of vertices are used; the surface genus is
irrelevant. \(\square\)

Apply this lemma to \(D_B\). If it gives a circuit, break one transition
into two unconnected terminal copies of its vertex. Reading each diagonal
edge as its original face gives a path through all faces once. Its entry
and exit corners in every face are the chosen opposite corners, and its
repeated hinge labels have noncrossing local pairings. The quadrilateral
diagonal lemma and the strip lemma now give the desired unfolding. If all
four corners of every face are extreme, every selected support pair is
strict, giving the stated point-contact refinement. This proves Theorem 2.
\(\square\)

The local-switch argument is the same noncrossing principle used for
vertex unfolding in [3], stated here with its parity and genus hypotheses
explicit.

**Example.** The rhombic-dodecahedral incidence structure has a color
class of six vertices, all of degree four. One way to see this is to take
the incidence graph between the eight vertices and six faces of a cube:
the six face vertices have degree four, while the eight cube vertices have
degree three. The radial embedding has twelve quadrilateral faces, one
per cube edge. Therefore every embedded realization of this incidence
structure with convex quadrilateral faces has a vertex unfolding, even
without requiring its face shapes to be parallelograms.

## 6. An exact thirteen-face convex refinement that unfolds

The earlier seven-face obstruction has concave original faces. One natural
attempt to obtain a convex-faced obstruction is to subdivide those faces.
The following explicit convex refinement instead has a strict strip path.
The refinement changes the specified input faces; it is not an unfolding
of the intact seven-face example.

Use indices \(i=0,1,2\) modulo three, with \(e_i\) the coordinate unit
vectors, and put

\[
P=(20,20,20),\quad X_i=10e_i-10(1,1,1),\quad
Y_i=-4e_i,\quad C_i=-22e_i,\quad
D_i=-11(e_{i+1}+e_{i+2}).
\]

The thirteen faces, listed cyclically, are

\[
\begin{aligned}
A_i&=(P,X_{i+1},Y_i), & B_i&=(P,Y_i,X_{i+2}),\\
L_i&=(C_{i+1},D_i,X_i,Y_{i+1}), &
R_i&=(D_i,C_{i+2},Y_{i+2},X_i),\\
T&=(C_0,D_2,C_1,D_0,C_2,D_1).
\end{aligned}
\]

This is the same embedded surface as the scaled seven-face construction
in [4], with each concave quadrilateral split along \(P Y_i\), each
concave pentagon split along \(D_iX_i\), and the midpoint \(D_i\) marked
on its base edge. It has

\[
(V,E,F)=(13,24,13).
\]

The six triangles are nondegenerate. In its coordinate plane, \(L_0\)
has vertices

\[
(-22,0),\ (-11,-11),\ (-10,-10),\ (-4,0),
\]

whose consecutive cross products are \(22,4,180,198\), all positive.
The other five quadrilaterals are congruent under coordinate symmetries.
The last face \(T\) is the triangle \(C_0C_1C_2\) with three marked
side midpoints, so it is convex with flat marked corners.

An admissible path is

\[
\begin{aligned}
A_0-P-B_0-X_2-A_1-Y_1-R_2-D_2-L_2-Y_0-R_1-C_0-T\\
{}-C_1-L_0-D_0-R_0-C_2-L_1-X_1-B_2-Y_2-A_2-X_0-B_1.
\end{aligned}
\]

It uses all thirteen faces once and twelve distinct hinge labels. Every
internal port pair is strict, as the following exact table certifies.
Values appear in the cyclic face order defined above; \(x,y,z\) denote
the ambient coordinates. The minimum is the incoming port and the maximum
the outgoing port.

| Face | Incoming | Outgoing | Functional | Values in face order |
|:----:|:--------:|:--------:|:-----------|:---------------------|
| \(B_0\) | \(P\) | \(X_2\) | \(x-2y\) | \((-20,-4,10)\) |
| \(A_1\) | \(X_2\) | \(Y_1\) | \(7x-6y\) | \((20,-10,24)\) |
| \(R_2\) | \(Y_1\) | \(D_2\) | \(-2x-y\) | \((33,22,4,30)\) |
| \(L_2\) | \(D_2\) | \(Y_0\) | \(x+2y\) | \((-22,-33,-30,-4)\) |
| \(R_1\) | \(Y_0\) | \(C_0\) | \(-x\) | \((11,22,4,10)\) |
| \(T\) | \(C_0\) | \(C_1\) | \(x-y\) | \((-22,0,22,11,0,-11)\) |
| \(L_0\) | \(C_1\) | \(D_0\) | \(y-2z\) | \((-22,11,10,-4)\) |
| \(R_0\) | \(D_0\) | \(C_2\) | \(2y-z\) | \((-11,22,4,-10)\) |
| \(L_1\) | \(C_2\) | \(X_1\) | \(-2x+3z\) | \((-66,-11,-10,-12)\) |
| \(B_2\) | \(X_1\) | \(Y_2\) | \(3x-4y\) | \((-20,0,-30)\) |
| \(A_2\) | \(Y_2\) | \(X_0\) | \(4x-3y\) | \((20,30,0)\) |

The first and last faces are triangles, so their required single hinges
are strictly exposed. Restrict each displayed functional to its face
plane and rotate that face so the functional increases horizontally.
Unique supporting extrema give a strict strip placement. This certificate
uses only the displayed exact coordinates and inequalities.

## 7. What the positive theorems do not establish

The known simplicial-manifold theorem [3] handles all-triangular surfaces.
Theorem 1 adds all-parallelogram spheres and tori; Theorem 2 handles
bipartite convex quadrangulations of every genus under its degree-parity
hypothesis. Neither proves the mixed triangle/parallelogram case or the
unrestricted question for arbitrary convex original faces. Theorem 1
should not be abbreviated
as a theorem for all zonohedra: their faces need not all be quadrilaterals.

The accompanying [local-obstruction note](CONVEX_FACED_OBSTRUCTIONS.md)
shows that three prescribed congruent convex trapezoids may have no
nonoverlapping chain placement. More generally, a specified two-port
middle polygon permits every pair of convex leaves exactly when its ports
are weakly antipodal. These are restrictions on selected connections.
They do not exclude other global connection patterns in a closed surface.

Nor can a universal proof simply assume that every convex-faced polyhedron
has a single-face facet path. The truncated-cube example in [3] has eight
pairwise vertex-disjoint triangular faces and only six other faces, so no
such path can visit every face: the triangles would require at least seven
separating faces. This is a limitation of that proof strategy, not a
vertex-ununfoldability result.

### A sharper target for convex quadrilaterals

For a convex quadrilateral with four extreme vertices, both diagonals are
strict support pairs by the diagonal lemma. For adjacent corners with
interior angles \(\alpha,\beta\), the exact
criterion is \(\alpha+\beta\le\pi\), proved in the accompanying
local-obstruction note. Opposite adjacent pairs have complementary sums
adding to \(2\pi\), so at most two adjacent pairs fail the criterion;
if two fail, they share a corner. Theorem 2 settles the spherical case
whenever a color class has at most two odd-degree vertices. For the
remaining cases, a sufficient next step would be a face path avoiding
the at most two forbidden adjacent pairs per face. Sanders's theorem
supplies an unconstrained face path, but does not by itself enforce
these local port choices.

In particular, a hypothetical vertex-ununfoldable convex-quadrilateral
sphere must have at least four odd-degree vertices in each bipartition
class, hence at least eight odd-degree vertices overall. The odd count
in each class is even by the handshake lemma applied to its diagonal
graph; Theorem 2 excludes zero and two. This is a necessary condition,
not a sufficient condition for ununfoldability.

## References

1. D. P. Sanders, *On paths in planar graphs*, Journal of Graph Theory
   **24**(4) (1997), 341–345.
   [Publisher abstract](https://onlinelibrary.wiley.com/doi/abs/10.1002/%28SICI%291097-0118%28199704%2924%3A4%3C341%3A%3AAID-JGT6%3E3.0.CO%3B2-O).

2. J. Fujisawa, A. Nakamoto, and K. Ozeki, *Hamiltonian cycles in bipartite
   toroidal graphs with a partite set of degree four vertices*, Journal of
   Combinatorial Theory, Series B **103**(1) (2013), 46–60.
   DOI: [10.1016/j.jctb.2012.08.004](https://doi.org/10.1016/j.jctb.2012.08.004).
   [Author manuscript](https://tgt.ynu.ac.jp/ozeki/2010FNO.pdf),
   Proposition 7 and Theorem 8, printed page 7.

3. E. D. Demaine, D. Eppstein, J. Erickson, G. W. Hart, and J. O'Rourke,
   *Vertex-Unfoldings of Simplicial Manifolds*, Proceedings of the 18th
   Annual ACM Symposium on Computational Geometry (2002), 237–243.
   [Author manuscript](https://erikdemaine.org/papers/VertexUnfolding_SoCG2002/paper.pdf).

4. *Seven faces are necessary and sufficient for vertex-ununfoldability*,
   companion research draft, 9 December 2026,
   [paper](proof/vertex/seven-face-construction.pdf) and
   [exact construction](proof/vertex/seven-faces.md).
