# Vertex unfolding with convex faces: research status

This note records the earlier 9 December 2026 results. The
[10 December continuation](proof/vertex/convex-faced-frontier.md) adds a
complete seven-face hand theorem, arbitrary combinatorial prisms, and a
complete theorem for at most three nontriangular faces, followed by an exact
computer-assisted eight-face extension. The unrestricted convex-faced
problem remains open. The PDF linked below contains the earlier results.

## Global results obtained

**Every finite embedded polyhedral surface of orientable genus zero or one
whose original faces are nondegenerate parallelograms has a nonoverlapping
vertex unfolding preserving every original face.**

The faces need not be congruent. Their sizes and shapes are unrestricted,
and the surface need not bound a convex body. The original cellulation must
be a simple, face-to-face polyhedral cell complex. Adjacent coplanar faces
are permitted if they were already distinct original faces. No new
subdivision of a geometric face is used in the unfolding.

The proof is in [the standalone paper](../paper/convex_faced_vertex_progress.pdf)
and [the positive-results note](CONVEX_FACED_POSITIVE.md).
For a sphere, it combines an exact face-count argument with Sanders's
prescribed-edge Hamiltonian-path theorem. For a torus, it applies the
vertex-face-curve theorem of Fujisawa, Nakamoto, and Ozeki. The geometric
step puts whole faces into consecutive supporting strips.

This establishes a class with an unrestricted number of faces. By itself,
this first theorem does not cover arbitrary convex quadrilaterals, mixtures
of triangles and parallelograms, higher-genus surfaces, or all zonohedra:
centrally symmetric faces can have more than four sides.

**A second theorem permits arbitrary convex quadrilateral faces and any
genus:** if the original vertex graph is bipartite and one color class has
at most two odd-degree vertices, the surface vertex-unfolds with all faces
intact. Degrees refer to the original edges. Every spherical quadrangulation
is already bipartite, so only the parity condition needs to be checked there.

The proof is elementary. Select the black diagonal of every face. These
face-labeled diagonals form a connected multigraph on the black vertices,
whose degrees equal their original degrees. The parity condition supplies
an Euler trail. Opposite corners of a convex quadrilateral are weakly
antipodal, and strictly so when all four corners are extreme. Uncrossing
the trail's connections at repeated vertices and placing the faces in
supporting strips gives the unfolding. Uncrossing is local to vertex
neighborhoods and works in every genus.

In particular, **every embedded convex-quadrilateral realization of the
rhombic-dodecahedron combinatorial map vertex-unfolds**: its six vertices
in one color class all have degree four. The faces need not remain rhombi
or parallelograms. The parity theorem imposes no upper bound on the number
of faces or genus, but it does not cover every quadrangulation.

Conversely, a hypothetical vertex-ununfoldable convex-quadrilateral sphere
must have at least four odd-degree vertices in each color class, hence at
least eight altogether. Each color's odd count is even by the handshake
lemma applied to its diagonal graph; the theorem rules out counts zero
and two. This is a necessary condition, not a counterexample criterion.

## Exact local results

[The obstruction note](CONVEX_FACED_OBSTRUCTIONS.md) proves the following.

| Result | Scope |
|---|---|
| Two specified vertices of a convex middle polygon accommodate every pair of convex leaves exactly when they are weakly antipodal | Complete characterization of prescribed three-face chains |
| Every other pair can be obstructed by two congruent isosceles triangular leaves | All rotations and reflections are covered |
| Three congruent convex trapezoids can obstruct a prescribed chain | Explicit coordinates, with no hierarchy of face sizes |
| Every vertex pair is weakly antipodal exactly for triangles and parallelograms | Classical antipodal-set classification, with an elementary proof and its unfolding interpretation |
| A sphere made entirely from the obstructing congruent trapezoids is impossible | Edge-length classes force an impossible degree sum |
| An ordinary capped prism made from those trapezoids is impossible | The cap circumradius and leg lengths contradict each other |

The congruent example is

\[
K_m=\operatorname{conv}\{(-1,0),(1,0),(m+1,1),(-m-1,1)\},
\qquad m\ge4.
\]

Attach copies at the two endpoints of the middle face's narrow base,
using narrow-base corners of the leaves. Each leaf avoiding the middle
face must contain \((0,-2/3)\) in its interior. Hence the leaves overlap.
This is a prescribed connection obstruction, not a closed polyhedron
counterexample. A polyhedron can choose other connections.

## A proposed counterexample that does unfold

Splitting the old seven-face example into thirteen convex faces restores
a strict supporting-strip path. The paper and positive-results note give
the coordinates, all thirteen faces, the twelve distinct hinges, and an
exact table of supporting functionals. Thus that direct convexification
does not produce the desired counterexample.

The original seven-face theorem concerns a different class: its faces
include nonconvex polygons. The two statements are compatible because
introducing additional original edges changes which cuts are allowed.

## What the next proof must resolve

For a positive theorem on arbitrary convex quadrilaterals without the
parity restriction, the next
specific target is a facet path whose entry and exit vertices are weakly
antipodal on every face. Both diagonal pairs of a convex quadrilateral
are weakly antipodal, and strictly so when all four corners are extreme.
An adjacent pair is permitted exactly when its
two interior angles sum to at most \(\pi\). At most two adjacent pairs are
forbidden, and if there are two they share a corner. The graph theorem
used here does not enforce these additional local restrictions.

A negative solution must instead realize a closed embedded convex-faced
surface and rule out **every** connected admissible pattern of original
connections. It must handle branching, multiple faces at a hinge,
retained-edge blocks, and attachments at alternative corners. Ruling out
one face order or one supporting-strip construction is insufficient.

The distinct-hinge construction also has a precise topological limit.
For a closed orientable quadrangulation of genus \(g\),
\(F=V+2g-2\). If \(g\ge2\), a path through all faces has
\(F-1>V\) hinges and therefore must repeat an original vertex. This is a
limit of this construction, not an obstruction to vertex unfolding.

## Literature and novelty audit

The relevant established results were checked in primary sources:

- Demaine, Eppstein, Erickson, Hart, and O'Rourke,
  [*Vertex-Unfoldings of Simplicial Manifolds*](https://erikdemaine.org/papers/VertexUnfolding_Kuperberg2003/paper.pdf)
  (2003): every connected triangulated two-manifold unfolds, including
  arbitrary genus and boundary. The supporting-strip method is established
  there. Their truncated-cube example shows that general polygonal surfaces
  need not have facet paths.
- Sanders, [*On paths in planar graphs*](https://doi.org/10.1002/%28SICI%291097-0118%28199704%2924%3A4%3C341%3A%3AAID-JGT6%3E3.0.CO%3B2-O),
  *Journal of Graph Theory* 24 (1997), 341-345: the prescribed-edge
  Hamiltonian-path theorem used for spheres.
- Fujisawa, Nakamoto, and Ozeki,
  [*Hamiltonian cycles in bipartite toroidal graphs with a partite set of degree four vertices*](https://tgt.ynu.ac.jp/ozeki/2010FNO.pdf)
  (2013), Proposition 7 and Theorem 8: the radial-graph/vertex-face-curve
  result used for tori. Their quadrangular map need not itself be bipartite.
- Endo and Suzuki,
  [*Vertex unfoldings of tight polyhedra*, arXiv:1109.0001v3](https://arxiv.org/pdf/1109.0001v3)
  (18 February 2013), Theorem 1.2: nontriangular faces that are pairwise
  vertex-disjoint. The actual v3 theorem is broader than the older indexed
  abstract. This audit uses that version explicitly.
- Garcia, Gutierrez, Ruiz, and Winslow,
  [*Vertex Unfoldings of Orthogonal Polyhedra: Positive, Negative, and Inconclusive Results*](https://andrewwinslow.com/papers/vufortho-cccg18.pdf)
  (2018): genus-zero/one polycubes and grid vertex unfoldings of orthogonal
  polyhedra. Grid cuts can subdivide original faces, so that conclusion and
  preservation of arbitrary original parallelogram faces have different
  hypotheses.
- Abel, Demaine, and Demaine,
  [*A Topologically Convex Vertex-Ununfoldable Polyhedron*](https://zacharyabel.com/papers/Vertex-Ununfoldable_ADD11_CCCG.pdf)
  (2011): a nonconvex-faced counterexample and the still-unresolved
  convex-faced question. No later resolution was located in this audit.
- Danzer and Grunbaum, [*Uber zwei Probleme bezuglich konvexer Korper von
  P. Erdos und von V. L. Klee*](https://doi.org/10.1007/BF01193107) (1962):
  the classical antipodal-set theorem underlying the polygon classification.

No primary source stating the full parallelogram-faced genus-zero/one
geometric consequence was located. That is a search outcome, not proof of
publication novelty. The Hamiltonicity theorems, the simplicial unfolding
theorem, and the antipodal-set classification are prior work.

## Verification status

The sphere proof, torus reduction, diagonal-graph parity theorem and its
noncrossing Euler construction, strip geometry, optional removal of
unintended boundary contacts, exact leaf obstruction, and polygon
classification received separate pen-and-paper audits. The small numerical
plotting script illustrates the proved constructions; it is not a universal
proof certificate. These checks are not peer review or Lean verification.

This work adds separate research files. Existing edge results and their
Lean files are not part of the new changes.
