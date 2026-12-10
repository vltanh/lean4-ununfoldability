# Convex-faced edge unfolding: smaller obstructions and the remaining minima

Research note, 2026-12-10. No Lean build, compilation, elaboration, or kernel check was performed.

## Current outcome

**A new integer construction has `(V,E,F)=(7,13,8)`. The sharp global
minimum is not solved.** The construction and its short forced-cut-cycle
proof improve all three counts of the `(8,15,9)` construction found in the
audited literature.

| Item | Result | Evidence |
|---|---|---|
| New obstruction | Integer, star-shaped, strictly convex-faced example with `(V,E,F)=(7,13,8)` | [Seven angle constraints force three cut paths and a cycle](convex-faced-seven-vertices.md); exact replay of all 585 trees |
| Pen-and-paper obstruction family | Explicit coordinates for every real `t ≥ 32`, with the same counts and every selected sector greater than `2π + π/8` | [One uniform angular estimate and the forced cycle](convex-faced-seven-vertex-family.md); no enumeration or numerical angle evaluation |
| Symmetric illustration | Integer example with `(V,E,F)=(8,14,8)` | [Four triangular detours force a cut cycle](convex-faced-eight.md); exact replay of all 1,176 trees |
| Prior construction | Rational star-shaped example with `(V,E,F)=(8,15,9)` | [All 1,815 trees checked exactly](convex-faced-nine.md); existence is due to Lubiw–Lucier |
| Sharp local minima | **`(V_local,E_local,F_local)=(7,13,8)`**, also for star-shaped surfaces | [Universal local lower bound](local-overlap-minima.md), with exact integer certificates for all 46 smaller incidence types; attained by the new construction |
| Universal face lower bound | Every eligible surface with at most five convex faces unfolds | [Structural proof including flat subdivisions](five-face-convex-lower-bound.md) |
| Current count reduction | **46 incidence types** cover `V ≤ 6` or `F ≤ 7` | [Cellular census and exact witness checker](../../../scripts/edge/convex_faced_minima_census.py); original 314-type envelope retained |
| Closed geometric families | **15 of the 46 current types**; 31 across the historical envelope | [At most one nontrivalent vertex forces convexity](one-exception-convexity.md), with a complete flat-case argument, plus the other proved families |
| Remaining global classification | **31 types**, with continuous geometric parameters | No universal geometric completeness claim |
| Local obstruction exclusion | The selected negative-curvature and opposite-cut conditions cannot force failure on all 44 types with `V ≤ 7` | [Angle-budget proof and 39 rational certificates](local-angle-obstructions.md) |
| Triangular bipyramid | Every realization has an edge unfolding among 27 specified cut trees | [Two supported fans on opposite sides of a common edge](triangular-bipyramid-unfolding.md); nonconvex and flat cases included |
| Limit of the two-fan extension | A four-face cap of a convex quadrangular pyramid need not support two boundary edges | [Exact counterexample](four-face-cap-support-obstruction.md), covering all eight dual trees and sixteen support failures |

The currently established count intervals are

\[
6\le V_{\min}\le7,\qquad
10\le E_{\min}\le13,\qquad
6\le F_{\min}\le8.
\]

The lower vertex bound now covers all five-vertex types: tetrahedra,
quadrangular pyramids, and triangular bipyramids. The lower edge bound
follows directly from Euler together with `V ≥ 6` and `F ≥ 6`. The upper
bounds are attained simultaneously by the new seven-vertex example,
but this does **not** show that the three true minima are attained by it.

The next full mathematical obligation is to prove global edge unfoldability
for every realization in the 31 remaining active incidence families, or to find
a smaller obstruction and revise the target. A successful local angle test,
a sampled nonoverlapping net, or an abstract incidence count does not discharge
that obligation.

The pen-and-paper continuation also gives two useful global reductions.
[CF007](cf007-global-unfolding.md) can be replaced, without changing any
intact face metric or successful hinge pattern, by two convex caps on
opposite sides of a common triangle; its flat-cap cases unfold. For an
[arbitrary convex cube](convex-small-families.md), two three-face stars
give 54 candidates with explicit necessary-and-sufficient support tests.
The needed universal global separation or common-support statement is
still unproved in both cases. A further [exact refinement](stacked-six-vertex-reduction.md)
places CF004/006/007/009 in one eight-triangle template with specified
diagonals required to stay uncut. It proves that every CF004 realization
is star-shaped, and settles its degenerate-diagonal cases, while giving an
explicit inward tetrahedron that prevents treating all four types as
outward unions. These reductions do not change the 31 open incidence labels.
The CF007 note also gives an exact rational-coordinate example in which
both residual trees pass every local angle test but have certified remote
interior overlaps. Thus the proposed local-to-global implication for
those two trees is false, rather than merely unproved.

### Current six-vertex proof frontier

Only CF004, CF006, CF007, CF008, and CF009 need a universal unfolding
theorem to establish `V_min=7`; the other 26 open active types concern
the independent edge and face minima. The [exact algebraic formulation](six-vertex-real-algebraic.md)
includes all 1,283 original dual trees and all eligible weakly convex
realizations. Its compact version uses eight independent local face-frame
variables per map and 1,535 shared overlap predicates after a proved
trivalent-fan pruning step. No solver has established infeasibility or
produced a smaller obstruction.

The new [complete CF007 coordinate domain](cf007-complete-coordinate-domain.md)
uses ten parameters and three elementary quadrilateral inequalities;
every point is embedded, and every remaining nonflat metric is represented.
It also proves that solving the strict domain would settle the weak
boundary by a finite-tree limit. The [supported-petal theorem](cf007-supported-petal-region.md)
provides a prescribed original-edge net on a full-dimensional nonconvex
region of that domain, with an exact extension by three radical
inequalities.

For CF008, a [three-panel strip proof](cf008-scalene-twisted-prism.md)
covers every embedded centered twist of any scalene triangular prism,
with arbitrary positive height. It also covers congruent-base,
equal-spoke metrics whenever the two retained corresponding vertex pairs
have nonnegative curvature. The [equilateral version](cf008-parallelogram-strip.md)
gives 27 successful trees and permits any prescribed edge matching to
stay uncut. The octahedral refinement identities for CF004 and CF006
are recorded there with their required uncut diagonals.

Independent mathematical audits found these statements correct. The
compact encoding's regression checker agrees with independent planar
developments and polygon clipping on five ordinary and three flat-corner
fixtures; that check is implementation evidence, not a universal proof.
**No complete incidence family is newly closed: 15 active types are
universally unfoldable and 31 remain open.**

The later [intrinsic star argument](nonnegative-universal-vertex.md)
closes **all nonnegative-curvature realizations of CF007 and CF009**.
Their universal original vertices provide shortest-path stars consisting
entirely of original edges. The separate
[octahedral surgery theorem](cf008-nonnegative-curvature.md) closes
**all nonnegative-curvature CF008 realizations**, without symmetry or
metric equalities: choose a vertex with curvature at least `2*pi/3`,
star-unfold from its opposite, and move one triangular end piece of angle
less than `pi/2` into the globally empty angular region. This restores
the two original triangles and gives one of 24 specified cut trees.
The proof includes zero-curvature labels and flat convex metric carriers.

The appendix gives additional all-nonnegative-curvature regions:
CF004 is covered if `kappa(0)>=pi/2` or `kappa(2)>=pi/2`; CF006 is
covered if `kappa(2)>=pi/2`, `kappa(3)>=pi/2`,
`kappa(0)>=2*pi/3`, or `kappa(1)>=2*pi/3`. More precise face-angle
criteria are stated in the proof. These are statements about whole
curvature regions, not sampled nets. All five complete six-vertex
families still remain open, so the global count bounds do not change.

### The local minimum is resolved

The new [local minimum theorem](local-overlap-minima.md) proves that every
eligible surface with `V ≤ 6` or `F ≤ 7` has a cut tree with no connected
vertex sector of angle greater than `2π`. The reduction first shows that
there can be at most three negative-curvature vertices. It then treats
all 46 incidence maps: 198 of 214 possible negative-vertex sets have a
tree whose relevant sectors contain at most two faces; the remaining
16 cases are excluded by 68 exact integer angle identities covering all
530 minimal patterns of excessive sectors. All 28,277 cut trees are
accounted for.

Consequently **seven vertices, thirteen edges, and eight faces are the
sharp separate minima for unavoidable 1-local overlap**. The new example
attains all three. This also holds in the star-shaped subclass.

The distinction from the global problem is precise: the local theorem
does not exclude intersections between different copies of an original
vertex or between distant faces. Every smaller global obstruction, if
one exists, must defeat the locally valid trees through such intersections.
The finite replay establishes the mathematical certificate claim; its
complete census and angle argument have not been formalized in Lean.

## 1. Scope and corrected literature baseline

The class under study consists of embedded polyhedral spheres with intact convex polygonal faces and a simple three-connected original graph. The solid itself need not be convex. The star-shaped subclass additionally has a point in its interior from which the entire surface is visible. Face counts always refer to original polygonal faces, without adding diagonals as permitted cuts.

**Thirteen is not the best published upper bound found in this audit.** Grünbaum's 2002 paper proves a 13-face star-shaped convex-faced obstruction and conjectures that every such polyhedron with at most 12 faces has a net. His scope is explicitly star-shaped; it is not a conjecture about every convex-faced sphere. His notion of net permits holes from a forest of cuts, and he separately discusses tree-cut nets. [G02]

Lubiw and Lucier's workshop paper instead states a star-shaped obstruction with **nine convex faces**, improving thirteen. Lucier's Waterloo thesis gives the detailed construction in Section 4.4: eight vertices, six triangular faces, three convex quadrilateral faces, and hence fifteen edges. Theorem 4.4.6 supplies a nondegenerate star-shaped realization. Section 4.4.4 perturbs the initially coplanar quadrilaterals so adjacent faces are no longer coplanar. Thus excluding coplanar adjacent faces does not restore the proposed bound thirteen. The thesis conclusion asks whether nine is minimal and suggests it may not be. [LL05, L06]

This audit found no retraction, correction, or smaller convex-faced example
in the searched sources. That is a search result, not a proof of absence.
The nine-face construction was reconstructed and verified at explicit
rational coordinates. It remains prior work and is not presented as a new
existence discovery. The subsequent constructions in this repository have
triples `(8,14,8)` and `(7,13,8)` and complete independent mathematical
proofs. They are smaller than the nine-face construction located in the
audit; an exhaustive novelty or priority claim is not made.

There is a bibliographic inconsistency: Akitaya et al.'s 2019 extended abstract still cites thirteen as the convex-faced bound. Its smaller six-face and six-vertex examples contain nonconvex faces, so those do not answer the present question. The 2019 abstract also asserts lower bounds that the 2025 Demaine–O'Rourke update describes as still open in the unrestricted-face class. Consequently, the old abstract should not be treated as a reliable current statement of sharp minima. [ADETU19, DO25]

## 2. What would constitute a complete sharp result

If the new seven-vertex count triple is sharp in our class, the required
lower bounds are

\[
  V\ge7,\qquad F\ge8
\]

for every edge-ununfoldable surface. Euler's formula then gives

\[
  E=V+F-2\ge13.
\]

Together with the actual obstruction of counts \((V,E,F)=(7,13,8)\), these
would prove all three global count minima. **These lower bounds are targets,
not established results in this note.** A smaller example would change the
target again.

The two lower-bound tasks are equivalent to proving edge unfoldability for
every eligible geometric realization with either \(V\le6\) or \(F\le7\).
A census of abstract graphs does not itself prove this geometric assertion.

For the face bound, minimum degree three and Euler give

\[
  3V\le2E=2(V+F-2),\qquad V\le2F-4\le10,\qquad E\le3F-6\le15.
\]

For the vertex bound, face degree at least three gives \(E\le3V-6\le12\)
and \(F\le2V-4\le8\).

## 3. Current 46-type target and the historical 314-type envelope

The new target contains 10 vertex-bounded types (`V ≤ 6`) and 44
face-bounded types (`F ≤ 7`). Their intersection contains 8 types, so

\[
10+44-8=46.
\]

Fifteen have existing universal unfolding proofs; the other 31 remain
globally open. The exporter records this target explicitly in
`current_minimum_search`, including every active and open identifier.
It also labels `CF022` and `CF084` as containing certified obstructions;
that is an existence statement, not a claim about every realization of
those incidences.

The original envelope is preserved below so existing identifiers and
source witnesses remain stable. Its scope was `V ≤ 7` or `F ≤ 8`, the
target before either smaller obstruction was constructed.

Three-connected planar graph duality exchanges vertices and faces and preserves edges. The published counts for orders four through eight are \(1,2,7,34,257\). Thus the \(F\le8\) task has 301 types, obtained by dualizing the graphs with at most eight vertices. The \(V\le7\) task has 44 types. Their intersection has 31, giving

\[
  301+44-31=314.
\]

Equivalently, add to the 301 face-bounded types just the eight types of counts \((7,14,9)\) and five types of counts \((7,15,10)\). These counts agree with Table 9 of Brinkmann–McKay. [BM07]

The complete family table is:

| Vertices | Edges | Faces | Types |
|---:|---:|---:|---:|
| 4 | 6 | 4 | 1 |
| 5 | 8 | 5 | 1 |
| 5 | 9 | 6 | 1 |
| 6 | 9 | 5 | 1 |
| 6 | 10 | 6 | 2 |
| 6 | 11 | 7 | 2 |
| 6 | 12 | 8 | 2 |
| 7 | 11 | 6 | 2 |
| 7 | 12 | 7 | 8 |
| 7 | 13 | 8 | 11 |
| 7 | 14 | 9 | 8 |
| 7 | 15 | 10 | 5 |
| 8 | 12 | 6 | 2 |
| 8 | 13 | 7 | 11 |
| 8 | 14 | 8 | 42 |
| 9 | 14 | 7 | 8 |
| 9 | 15 | 8 | 74 |
| 10 | 15 | 7 | 5 |
| 10 | 16 | 8 | 76 |
| 11 | 17 | 8 | 38 |
| 12 | 18 | 8 | 14 |
| **Total** | | | **314** |

### Local replay of the count

The arithmetic was also checked directly against the restored repository file
`data/vertex/minima/minima_cell_census.json.gz`, SHA-256
`60d8b0b770c8f3c8e453dd95832f0ba5daf17fa70bd1a00775bb646f6627b43a`.

The file contains 2,907 records, distributed by vertex count as
`{4: 1, 5: 2, 6: 7, 7: 34, 8: 257, 9: 2606}`. A standalone Python replay:

1. Selected all 301 records with at most eight vertices.
2. Constructed each dual using the two incident face labels of every original boundary edge; checked that every edge had exactly two owners and that the dual retained the edge count.
3. Added all 44 original graphs with at most seven vertices.
4. Deduplicated using an exact backtracking graph-isomorphism test, with no probabilistic hash used as an equality test.
5. Obtained 314 distinct graphs and the table above.
6. Checked that deleting any zero, one, or two vertices leaves each graph connected.

This is a check of the available combinatorial data and the reduction arithmetic. It does not certify geometric unfoldability, the Lean census proof, or all semantic hypotheses of the formal surface model. Planarity and the original census coverage are inherited from the existing census construction and the cited enumeration, not newly proved by this replay.

The production exporter additionally retains full face cycles and vertex
rotations and checks every source-to-representative vertex and face bijection.
There are 345 source witnesses, including the 31 duplicates. The supplied
data mark 31 historical families closed by the pyramid, cubic-dome,
[one-exception dome](one-exception-convexity.md), and
[triangular-bipyramid](triangular-bipyramid-unfolding.md) arguments. The other
281 historical families remain open, and two contain the explicit
obstructions. Only 31 of those open families are in the current 46-type
minimum target. The generated labels do not replace those
mathematical proofs. Every record with `V ≤ 5` or `F ≤ 5` now has a checked
incidence witness identifying one of the proved families.

```bash
python scripts/edge/convex_faced_minima_census.py --check
```

The data are in
[`convex_faced_minima_census.json.gz`](../../../data/edge/convex_faced_minima_census.json.gz).

## 4. Connected edge layouts, holes, and spanning trees

Use a broad edge-layout definition: every original face is placed by a Euclidean isometry; placements agree pointwise on a selected set of whole original edges; the resulting **face adjacency graph through these edges** is connected; distinct face interiors are disjoint. Boundary contacts are allowed.

**Tree reduction.** A layout in this broad model exists if and only if one exists retaining a spanning tree of the original dual graph.

Proof: from a broad layout, choose any spanning tree of its connected retained-edge graph. Keep exactly those hinges, and change no face placement. Agreement along the remaining hinges still holds, the faces remain connected through them, and their interior intersections are unchanged. The converse is immediate. The abstract cut surface is a disk: root the tree and attach faces one at a time along their unique parent edges. Each step attaches a polygonal disk along one boundary edge. No claim about a simple embedded outer boundary follows if unrelated boundary points coincide in the plane.

This deals with holes **under the boundary-contact convention**. Cutting additional hinges can open a hole in the abstract surface without opening a positive-width slit in its planar image. Hence the argument does not by itself turn a net with holes into a simple polygon with injectively embedded boundary. That stronger convention needs a separate argument. Conversely, proving unavoidable interior overlap for every dual spanning tree excludes hole-bearing edge-connected layouts too, since additional cuts preserve all face images and all interior overlaps.

Connectivity through original vertices alone is insufficient for this reduction: it is the more permissive vertex-unfolding setting. Accidental planar contacts between unrelated faces also do not count as original edge hinges.

For convex faces, any two nonoverlapping faces retained along an edge must lie on opposite sides of the edge's supporting line. Otherwise a small interior neighborhood of a point in the relative interior of that edge lies in both faces. Consequently, a rooted dual tree determines its nonoverlapping development uniquely up to a global plane isometry: each child's edge agreement fixes the two possible placements, and the opposite-side condition fixes the choice. Reflections need not be enumerated independently for each tree.

### Relation to the current code

`Ununfoldability/Edge/Definitions.lean` defines `EdgeUnfoldable` and `RigidEdgeUnfoldable` for the specific five-face pyramid, using a retained dual tree, normalized base placement, edge-length equations, and strict hinge-side constraints. It is not a generic definition for arbitrary convex-faced surfaces.

`Ununfoldability/Vertex/VertexUnfolding.lean` is generic but deliberately allows arbitrary corner partitions and connectivity through retained corners. Its `HasVertexUnfolding` cannot serve as the generic edge-unfolding predicate. A new edge predicate should require connected whole-edge adjacency and isometric intact-face placements. The tree-reduction lemma above belongs between that broad predicate and a finite tree checker.

The new uncompiled source module
[`Model.lean`](../../../Ununfoldability/Edge/ConvexFaced/Model.lean) defines this
generic edge predicate on actual surfaces and proves the same-placement tree
restriction and the equivalence of broad and tree layouts. It also supplies
the elementary Euler count reductions. The source has not been elaborated or
kernel-checked. Neither a complete new counterexample surface theorem nor the sharp minimum
is a declaration in this new module.

The bipyramid continuation adds three uncompiled modules:

- `MantleSupportChoice.lean` proves the complete arithmetic choice of at least
  two supported edges from explicit angle and side-order data.
- `BipyramidTrees.lean` defines the 27 cut choices, checks their original-edge
  incidence and parent trees with `decide`, and proves connectivity from
  the parent chains. It also counts all 75 rooted primal trees.
- `HalfPlaneGluing.lean` proves the cross-patch interior separation and
  constructs an actual `EdgeLayout` when rigid maps, supporting bounds,
  within-patch nonoverlap, and original-hinge connectivity are supplied.

The spatial angle extraction, fan height formulas, and canonical rigid fan
construction have not yet been assembled into a Lean theorem for every
actual triangular-bipyramid surface. The one-exception convexity theorem
is also a mathematical proof only. These limitations are separate from
the still-open sharp-minimum problem; no formal surface theorem is claimed
merely because its arithmetic or graph components are present.

`EightFaceTrees.lean` and `SevenVertexTrees.lean` add the actual original
face cycles and exact dual incidence for the two new examples. Each proves
that any connected retained graph has a specified bad local sector, by a
two-coloring argument. These statements do not assume a spanning tree or
an ununfoldability conclusion. `SevenVertexAngles.lean` computes the
fourteen corner Gram values from the integer coordinates, proves their
strict arccos comparisons, checks the consecutive-sector incidence, and
combines these facts with the graph proof. `CornerConeOverlap.lean` turns
strict determinant tests into an explicit common interior point of two
actual convex regions. Constructing the actual surfaces, transporting
angles through arbitrary rigid maps, and deriving coherent polar coordinates
remain geometric Lean obligations. `PolarFanOverlap.lean` already proves
actual interior overlap from angular excess for explicitly coherent
three- and four-face polar fans.

## 5. Discovery attempts and verification limits

The eight-face octahedral family obtained by placing two off-plane apices
over the earlier concave quadrilateral was searched in 3,000 random instances
and 6,000 subsequent mutations. The best samples retained two nonoverlapping
trees. Independently contracting an outer edge of the nine-face example also
produced many nets. These tests found no smaller obstruction; they do not
prove one is impossible.

Historically, for the five-vertex triangular bipyramid, 20,000 exploratory metrics each
had a net among twelve particular strips. The [local strip theorem](bipyramid-local-unfolding.md)
proves only the local nonoverlap part. Five global face-pair collisions remain
to control for that particular strip construction. A proposed six-tree shortcut was rejected after a counterexample
to that shortcut was found. An additional exact rational witness proves that
the local angle selection conditions can permit a first/last-triangle overlap
even for a convex symmetric bipyramid; merely swapping its apices does not
fix that strip. Coverage by all twelve base-label/apex choices remains open.
The new [two-fan proof](triangular-bipyramid-unfolding.md) resolves
bipyramid unfoldability using a different complete family of 27 trees;
the twelve-strip question is no longer an obstacle to that result.

The selected discovery scripts and reports are retained under
`scripts/edge/discovery/` and `data/edge/discovery/`. They use floating point
and are not proof inputs.

The natural attempt to extend the two-supported-fans proof to a tetrahedron
glued to a quadrangular pyramid fails at a specific lemma: its remaining
four-face cap need not have two supported boundary edges. The
[integer-coordinate counterexample](four-face-cap-support-obstruction.md)
certifies this for every possible tree layout. This is a support-condition
obstruction; the cap itself has an ordinary unfolding. It leaves the larger
minimum cases open and prevents treating that gluing shortcut as a proof.

The [CF007 follow-up](small-global-obstacles.md) makes the failure more
specific: an embedded integer tetrahedron–pyramid gluing has **no common
supporting boundary edge at all**. Exact two-angle tests exclude all three
joining edges, independent of the chosen cap trees. The same note gives
a universally nonoverlapping four-face cap layout and the necessary local
inequalities for two promising full layouts. It leaves their remote-face
separation unproved and does not close the family.

The obstruction and census production certificate checks use exact
integer/rational arithmetic and run without an optimizer or external graph
enumerator. No Lean, Lake, build, compilation, comparator, or CI was run.

## Sources

- **[G02]** Branko Grünbaum, *No-Net Polyhedra*, Geombinatorics 11 (2002), 111–114, especially Conjectures 1–3. [Primary PDF](https://faculty.washington.edu/moishe/branko/BG244.Nonetpolyhedra.pdf)
- **[LL05]** Anna Lubiw and Brendan Lucier, *Local Overlaps in Unfoldings of Polyhedra*, Fall Workshop on Computational Geometry, 2005/2006. The author-hosted abstract cites a 2005 thesis in preparation; Microsoft's publication record dates the workshop item January 2006. [Coauthor-hosted PDF](https://cs.uwaterloo.ca/~alubiw/papers/localunf.pdf) · [Author publication record](https://www.microsoft.com/en-us/research/publication/local-overlaps-unfoldings-polyhedra/)
- **[L06]** Brendan Lucier, *Unfolding and Reconstructing Polyhedra*, M.Math. thesis, University of Waterloo (2006), §4.4 and §7. [University record](https://uwspace.uwaterloo.ca/items/69b70b9e-d3ba-4e86-98fc-042f61dea62f) · [University PDF](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/a6fcf674-1587-4f72-a74f-ca50ece1d230/content)
- **[ADETU19]** Hugo A. Akitaya, Erik D. Demaine, David Eppstein, Tomohiro Tachi, and Ryuhei Uehara, *Minimal Ununfoldable Polyhedron*, JCDCGGG 2019 extended abstract. [Primary PDF](https://erikdemaine.org/papers/MinimalUnunfoldable_JCDCGGG2019/paper.pdf). The journal successor is *Ununfoldable polyhedra with 6 vertices or 6 faces*, Computational Geometry 103 (2022), 101857. [Author record](https://erikdemaine.org/papers/MinimalUnunfoldable_CGTA/)
- **[DO25]** Erik D. Demaine and Joseph O'Rourke, *Updates to Chapter 22, Section 22.4: Ununfoldable Polyhedra*, September 3, 2025. [Primary update](https://gfalop.org/updates/22.4.pdf)
- **[BM07]** Gunnar Brinkmann and Brendan D. McKay, *Fast generation of planar graphs*, expanded version of MATCH 58 (2007), 323–357, Table 9. [Primary PDF](https://users.cecs.anu.edu.au/~bdm/papers/plantri-full.pdf)
