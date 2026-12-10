# PR #5: primary-literature audit for intact-face vertex unfolding

Audit date: 10 December 2026. This is a research note, not a claim to have resolved the general problem. No Lean compilation was performed.

## 1. Exact question and honest status

The target is an embedded polyhedral sphere with the incidences of a convex polyhedron, every **original** face a convex polygon, and no connected, nonoverlapping planar placement of those intact faces using original edge or vertex hinges. Vertex connections must be noncrossing in the original cyclic order. Overlap means overlap of face interiors; additional boundary contact is permitted but does not supply an original hinge.

Abel–Demaine–Demaine (2011), Section 3, explicitly leave the convex-faced, topologically convex question open and conjecture that a counterexample exists. Their counterexamples have concave faces. Targeted searches of primary papers and author/course pages did not locate a later resolution of the convex-faced question, an all-convex-quadrilateral theorem, or a published convex-faced vertex obstruction with any vertex/face count. This is a **search outcome**, not proof that no such result exists.

The Open Problems Project entry is not reliable evidence of a current comprehensive status: its displayed revision history ends in 2002, and its general simply-connected-face question was answered negatively in 2011. Use the actual 2011 paper for the precise remaining question. The 2025 MIT lecture still teaches the simplicial positive theorem, but that is not by itself a fresh assertion that every broader case remains open.

## 2. Primary positive results

### Simplicial manifolds: Demaine–Eppstein–Erickson–Hart–O'Rourke, 2002/2003

Theorem 1 covers every connected triangulated 2-manifold, allowing boundary and arbitrary genus; a vertex unfolding is computable in linear time. The triangles are the given facets. The proof finds a trail in the vertex–facet incidence graph visiting each facet exactly once, then rotates successive triangles into disjoint vertical strips. Its two ports on each triangle must differ. Crossings in the surface trail can be removed while preserving connectivity. Thus the result supplies unfoldings in our noncrossing model.

This theorem does not permit triangulating original polygonal faces and subsequently treating the new cuts as legal. Section 5 distinguishes nonsimplicial faces and notes that a facet path need not exist even for convex polyhedra. The truncated cube is a useful combinatorial failure of this method, not a counterexample to vertex unfoldability.

Primary PDF: <https://erikdemaine.org/papers/VertexUnfolding_SoCG2002/paper.pdf>

Expanded version: <https://erikdemaine.org/papers/VertexUnfolding_Kuperberg2003/paper.pdf>

### Tight polyhedra: Endo–Suzuki, 2013 preprint / 2014 journal

**Use arXiv v3, not stale search abstracts.** In v3, tight means that no two nontriangular faces share a vertex. Theorem 1.2 gives a vertex unfolding for every such polyhedron. Nontriangular faces need not be parallelograms or convex. The argument works with 3-connected plane graphs, precisely the combinatorial sphere class relevant here; do not extend it to arbitrary genus without a separate argument.

Theorem 2.6 permits prescribing any distinct entrance and exit vertices of every nontriangle simultaneously. Lemma 3.1 makes the resulting Hamiltonian vertex–face tour noncrossing. Lemma 4.1 chooses a longest vertex pair of each nontriangle as support ports, after which strip placement completes the proof.

Some indexes and the arXiv abstract still state an earlier, weaker condition involving mutually non-adjacent parallelograms. The PDF explicitly states the stronger theorem. No unrestricted adjacency extension is supplied.

Primary v3 PDF, dated 18 February 2013: <https://arxiv.org/pdf/1109.0001>

Journal: *Tokyo Journal of Mathematics* 37(1), 2014, 127–134, DOI <https://doi.org/10.3836/tjm/1406552434>. The journal endpoint exposed only an iframe during this audit; the theorem above was checked in the primary arXiv PDF.

### Orthogonal grid surfaces: Damian–Flatland–O'Rourke, 2006/2008

Every genus-zero orthogonal polyhedron has a grid vertex unfolding, using the grid induced by coordinate planes through vertices. Their Section 2 explicitly forbids crossing connections in surface cyclic order and allows boundary touching while forbidding interior overlap. Only the final flat state is required; a collision-free unfolding motion is not part of the result.

Thus a genus-zero polycube whose unit square cells are already the original faces is a positive class in our model. For a polyhedron with larger original faces, the theorem can introduce additional cuts and is not an intact-face theorem. Nor does it cover arbitrary skew convex quadrilateral faces.

Primary PDF: <https://arxiv.org/pdf/cs/0509054>

Published in *Discrete & Computational Geometry* 39, 2008, 213–238; DOI <https://doi.org/10.1007/s00454-007-9043-9>.

### Orthogonal follow-up: Garcia–Gutierrez–Ruiz–Winslow, 2018

Theorem 1 proves vertex unfoldability of genus-zero and genus-one polycubes using Hamiltonian face-dual paths. Corollary 2 gives grid unfoldings of genus-zero/one orthogonal polyhedra. Their Section 2 allows changing the cyclic order of faces at a vertex, so the positive genus-one extension needs additional checking before transfer to our model. The earlier genus-zero theorem already satisfies our condition.

Theorem 3 gives an orthogonal vertex obstruction with simple but **concave** faces. Theorem 4 fixes a particular cut pattern and rules out orthogonal planar arrangements, although nonorthogonal arrangements exist. It does not rule out every cut pattern or every vertex unfolding. In particular, their fixed-pattern example is expressly vertex- and edge-unfoldable.

Primary PDF: <https://andrewwinslow.com/papers/vufortho-cccg18.pdf>

## 3. What the published negative result does and does not prove

Abel–Demaine–Demaine define vertex unfolding through original-edge cuts and freely rotating original-vertex hinges, with no crossing connections. Their topologically convex examples are also star-shaped. A two-group disconnection proof forbids every light–dark hinge using either two corner angles whose sum exceeds a full turn, or an equality case whose forced placement overlaps farther away. Their perturbation uses only the strict angle-sum obstruction.

They specifically say the convex-faced extension is open, and explain that their local method does not directly extend. These results establish no convex-faced count upper bound. The paper's exact geometry and endpoint model matter more than the general phrase “topologically convex”.

Primary PDF: <https://erikdemaine.org/papers/VertexUnunfoldable_CCCG2011/paper.pdf>

Author landing page: <https://erikdemaine.org/papers/VertexUnunfoldable_CCCG2011/>

## 4. Elementary consequences useful for this project

The following proofs are supplied directly; they are not novelty claims.

### Convex faces cannot provide a pairwise forbidden-vertex-hinge gadget

Let two convex polygons have designated vertices. Each polygon lies in a supporting closed half-plane whose boundary passes through its designated vertex. Place the two designated vertices at the same point, rotate the first polygon into one half-plane and the second into the other. Their interiors are disjoint. For strictly convex corners one can leave a positive angular gap.

Consequently, two convex faces can always be hinged at a specified common original vertex in isolation. A successful obstruction must exploit compatibility of several hinges, global face positions, or surface topology. Merely reproducing the concave-face two-group proof with convex replacement polygons cannot work.

This does not say that arbitrary collections of convex faces can be placed simultaneously, or that any preselected hinge tree unfolds.

### Support ports give a constructive sufficient certificate

For a polygonal face F, call distinct vertices a,b a support pair if some nonzero linear functional h satisfies

\[
h(a)\le h(x)\le h(b)\quad(x\in F),\qquad h(a)<h(b).
\]

Choose one support pair for every face. Form a multigraph H on the original vertices, with one edge labelled by each face joining its selected pair. Suppose the non-isolated part of H is connected and H has zero or two odd-degree vertices. An Euler trail visits every labelled edge exactly once. Insert the corresponding face between its endpoint vertices to obtain a facet trail.

Draw each labelled edge as an arc inside its face. The resulting surface drawing has no crossings away from vertices. The standard local uncrossing operation replaces two alternating passages through a vertex by the noncrossing reconnection that keeps the Euler trail connected. It does not alter either selected endpoint of any face. After uncrossing, open an Euler circuit at one visit if necessary.

Place the first face in a vertical strip with its selected ports at the left and right supporting lines. Place each next face in the next strip, aligning its entrance port to the previous exit port. A rigid rotation achieves its selected projection direction; a translation aligns the hinge. All face interiors lie in pairwise disjoint open strips, and the chosen hinges keep the layout connected. Equalities at other boundary vertices cause only permitted boundary contacts.

This is a sufficient certificate. Its failure is not proof of vertex ununfoldability: layouts can branch, retain edges, use multiple hinges on a face, or fail to admit a single strip order.

### Every convex quadrilateral has more support pairs than just its diagonals

For a strictly convex quadrilateral A B C D, both diagonals give support pairs. To use B,D, project perpendicular to AC. A and C have equal projection, and the interior crossing of the diagonals places B and D strictly on opposite sides of that level. The A,C case is symmetric.

There is also an exact adjacent-port criterion. Write the interior angles at adjacent vertices A,B as α,β. Position AB horizontally, with the polygon above it. A projection direction making angle θ with AB supports A as its minimum and B as its maximum exactly when

\[
\alpha-\frac\pi2\le\theta\le\frac\pi2-\beta.
\]

Indeed the two inequalities express support against the other incident edge at A and B; convexity then controls the whole face. Thus A,B are support-compatible exactly when α+β≤π. Strict inequality permits strict support at both endpoints; equality is still usable when boundary contact is allowed.

For a quadrilateral the sums at the endpoints of opposite edges add to 2π. Therefore at least one of AB/CD and at least one of BC/DA is compatible. Those two chosen boundary edges meet. Together with the two diagonals, this implies:

> Every strictly convex quadrilateral has some vertex support-compatible with all three other vertices.

In the generic minimum case its support graph has four edges, a triangle with a pendant edge. A diagonal-only search omits legal choices and can falsely report failure of the sufficient certificate. Do not infer a geometric obstruction from the bipartition/parity of only the two diagonal graphs of a quadrangulation.

## 5. Consequences for this project

The repository already contains the support-strip method, the quadrilateral
support criteria, a diagonal-parity theorem, a parallelogram sphere/torus
theorem, and exact prescribed-port trapezoid obstructions. The elementary
arguments above confirm their relevant geometric scope; they are not
additional new results.

The starting [two-exception theorem](lower-bounds.md), combined with the
tight theorem, required an obstruction to contain at least three
nontriangular faces and an incident pair. The complete
[three-exception theorem](convex-faced-three-exceptions.md) now rules out
all configurations with at most three convex nontriangular faces, with
arbitrarily many triangles. Its ring and common-vertex constructions are
pen-and-paper proofs. Any convex-faced obstruction therefore needs at least
four nontriangular faces.

The new [seven-face theorem](convex-faced-seven-faces.md) has its own
pen-and-paper proof, independent of the earlier computational incidence
classification. Targeted searches found no primary source stating that
small-face theorem or the complete three-exception theorem; this remains
a search outcome, not a priority claim. The separate
[exact eight-face extension](convex-faced-eight-faces.md) uses a finite
computer-assisted certificate and gives `F >= 9`. Combining it with the
existing [nine-vertex theorem](count-minima.md) gives `V >= 10` and
`E >= 17`. These are repository results, not published convex-faced bounds
discovered in this audit.

A new convex-faced obstruction would answer the specific 2011 question.
Failure to find a support trail or a failed optimization of hinge rotations
would not prove such an obstruction. Nor does a simplicial edge obstruction
settle the vertex question: the published simplicial theorem still applies.

## 6. Current-status sources and source-quality caveats

- Precise original remaining question: Abel–Demaine–Demaine, Section 3, linked above.
- TOPP42, last displayed revisions in August 2002: <https://topp.openproblem.net/p42>. Its general status is stale; do not cite it alone as current verification.
- MIT Spring2025 Lecture17: <https://courses.csail.mit.edu/6.5310/spring25/lectures/L17.html>. It discusses the simplicial theorem; it does not certify an exhaustive current literature status.
- Authors' 2025 book update on edge obstructions: <https://gfalop.org/updates/22.4.pdf>. It concerns edge unfolding, not a convex-faced vertex resolution.
- 2022 small edge-obstruction paper author page: <https://erikdemaine.org/papers/MinimalUnunfoldable_CGTA/>. It is about edge obstructions and must not be repurposed as a convex-faced vertex result.

The general convex-faced vertex question is not resolved by this work.
The literature search found no later primary resolution. Positive family
theorems and prescribed-hinge obstructions should be stated with their
precise hypotheses.
