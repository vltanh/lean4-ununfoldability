# Edge and vertex ununfoldability of polyhedra

A concave quadrangular pyramid has no edge unfolding, yet its original faces unfold in one piece when vertex hinges are allowed. It attains the sharp edge-obstruction size bounds for embedded, topologically convex polyhedra. For vertex unfolding, the sharp minima in that class are ten vertices, fifteen edges, and seven faces, and the minimum number of pieces can grow without bound. [Manuscript (PDF)](docs/paper/main.pdf) · [Proofs](docs/proof/README.md)

![Orthographic views of the counterexamples. The five-face pyramid on the left has a notched ochre base. The seven-face polyhedron on the right shows teal quadrilaterals and ochre pentagons.](docs/figures/counterexamples.png)

*On the left, $C$ is the reflex corner of the pyramid's base. On the right, the colors identify the face groups that cannot share a hinge in a vertex unfolding.*

## Definitions

An **edge unfolding** connects the planar face copies along retained original edges. A **vertex unfolding** also allows original vertex hinges, with noncrossing connections in the cyclic order at each vertex. Both keep every original face intact and require pairwise disjoint face interiors. Every edge unfolding is a vertex unfolding. The pyramid shows that the converse fails.

Throughout, the surfaces are embedded polyhedral spheres with simple polygonal faces. From strongest to weakest, the convexity assumptions are:

| Class | Requirement |
| --- | --- |
| Geometrically convex | The surface bounds a convex solid. |
| Convex-faced and topologically convex | Every original polygonal face is convex, and the face incidences have a convex realization. |
| Topologically convex | The face incidences have a convex realization. The given solid and its faces may be concave. |

Each class is strictly contained in the class below it. A counterexample under a stronger assumption also belongs to the weaker class. A minimum proved in the weaker class gives a lower bound in the stronger class. Having triangular original faces implies convexity of the faces and is compatible with either convex or nonconvex solid geometry. [Definitions and the Lean model](docs/definitions.md)

## Results

| Assumptions | Edge unfolding | Vertex unfolding |
| --- | --- | --- |
| Topologically convex, concave faces allowed | **This project.** Sharp minima of five vertices, eight edges, and five faces. One pyramid attains all three. Lean checks its rigid edge-tree obstruction and normalized real family. | **This project.** Sharp minima $V_{\min}=10$, $E_{\min}=15$, $F_{\min}=7$, attained by one example, and a family requiring exactly $k+1$ pieces. The full minimum theorem now has an **uncompiled Lean draft**, including actual surfaces, general vertex unfoldings, complete census coverage, every residual, and the sharp example. [Count-minima proof](docs/proof/vertex/count-minima.md) · [Exact Lean status](docs/proof/vertex/lean-formalization.md). |
| Topologically convex, every original face convex | **New integer obstruction `(7,13,8)`**, with [a short forced-cut-cycle proof](docs/proof/edge/convex-faced-seven-vertices.md). It is embedded and star-shaped, with six triangles and two strictly convex quadrilaterals. **Sharp global minima remain open:** `6 ≤ V_min ≤ 7`, `10 ≤ E_min ≤ 13`, `6 ≤ F_min ≤ 8`. The current lower-bound target has 46 incidence types: 15 proved unfoldable and 31 open. | **Existence of an obstruction remains open.** [At most three nontriangular faces always unfold](docs/proof/vertex/convex-faced-three-exceptions.md), with arbitrarily many triangles. Every surface with at most eight faces also unfolds: [seven-face hand proof](docs/proof/vertex/convex-faced-seven-faces.md), then an [exact eight-face certificate](docs/proof/vertex/convex-faced-eight-faces.md). All [combinatorial prisms](docs/proof/vertex/convex-faced-prisms.md) unfold. [Research frontier](docs/proof/vertex/convex-faced-frontier.md). |
| Geometrically convex | **External claim.** Barish's pinned repository reports a triangulated counterexample and local independent-kernel checks. Its README says official Palomar verification has not been performed; this project has not audited that proof. See [provenance](docs/prior-work.md). | **Open.** Does every convex polyhedron admit a vertex unfolding of its original polygonal facets? The simplicial theorem applies to convex polyhedra with triangular facets. |

[Detailed results](docs/results.md) · [Sources and open questions](docs/prior-work.md)

The Palomar package selects these statements about `RigidEdgeUnfoldable`. The spatial vertices of the family are $(x,\sqrt r\,y,\sqrt r\,z)$ from the integer-coordinate pyramid.

| Declaration in `UnunfoldabilityChallenge` | Content |
| --- | --- |
| `edgeCounterexample` | There is no nonoverlapping rigid edge-tree net at $r=1$. |
| `family_edgeCounterexample` | There is no nonoverlapping rigid edge-tree net for any real $0<r\le1$. |

[Challenge](Palomar/Challenge.lean) · [Solution](Palomar/Solution.lean) · [Statement correspondence](docs/definitions.md#conventional-unfoldings)

## Convex-faced vertex continuation

[PR #5](https://github.com/vltanh/lean4-ununfoldability/pull/5) studies vertex
unfolding with every original convex polygon kept intact. Its new
[seven-face theorem](docs/proof/vertex/convex-faced-seven-faces.md) has a
complete hand proof: complete the dual, use nine small cubic incidences,
then transfer 32 explicitly printed support paths back to the original
surface. The reduction includes flat corners and needs no coordinate
sampling or computational classification.

An [exact computer-assisted extension covers eight faces](docs/proof/vertex/convex-faced-eight-faces.md).
The geometric support models and fourteen-type dual classification are
proved separately; 163 explicit paths cover all 21,583,641 model
assignments. Any convex-faced vertex obstruction must therefore have
`F >= 9`; with the existing vertex bound, `V >= 10` and `E >= 17`.

Two unbounded positive classes also have direct proofs: all convex-faced
combinatorial prisms, and **every surface with at most three nontriangular
faces**, with no restriction on how those faces meet. The ring and
common-vertex configurations are both settled. Thus any counterexample
would need at least four nontriangular faces. The entire `(7,13,8)` edge
obstruction family has an [explicit eight-face vertex unfolding](docs/proof/vertex/convex-faced-edge-family.md).

The earlier [parallelogram and diagonal-parity theorems](docs/CONVEX_FACED_POSITIVE.md)
and [exact prescribed-hinge obstructions](docs/CONVEX_FACED_OBSTRUCTIONS.md)
are preserved. The unrestricted convex-faced vertex question is still open.
No Lean work or compilation is part of this continuation.

The [counterexample-focused continuation](docs/proof/vertex/counterexample-search.md)
proves a stronger local obstruction: three congruent regular `n`-gons,
`n >= 13`, cannot form a nonoverlapping chain through adjacent corners of
the middle polygon, regardless of rotations, reflections, or the chosen
leaf corners. An integer 13-gon has 338 exact continuous-rotation
certificates. Shrinking-base guards also tolerate sufficiently small
filler patches. These are local obstructions; a closed convex-faced
counterexample is still missing. All 1,287 geometric examples in the
recorded search have positive unfolding certificates. The global conflict
model now includes transitive corner coincidences and requires a proved
infeasibility certificate before it could establish ununfoldability.
[Proofs and exact replay](scripts/vertex/counterexample_search/README.md).

## Convex-faced edge minimum continuation

The [seven-vertex construction](docs/proof/edge/convex-faced-seven-vertices.md)
has **7 vertices, 13 edges, and 8 strictly convex original faces**. It is the
boundary of two convex quadrilateral pyramids glued along one triangular
facet. Seven exact corner-angle inequalities force cut paths around all
three sides of that triangle, creating a cut cycle. This proves
ununfoldability without enumerating nets. A separate exact checker verifies
all 585 trees and all 8,192 cut subsets.

The new [parameterized pen-and-paper proof](docs/proof/edge/convex-faced-seven-vertex-family.md)
gives the same counts for every real `t ≥ 32`. A single bound on the
directions of long edges replaces the individual angle calculations:
all seven obstructing sectors exceed `2π + π/8`. This proof needs no
tree enumeration or numerical angle evaluation.

The [symmetric eight-vertex example](docs/proof/edge/convex-faced-eight.md)
has an even shorter angle calculation and the same forced-path mechanism.
Both improve on the nine-convex-face construction located in the audited
Lubiw–Lucier literature. The [current research note](docs/proof/edge/convex-faced-minima.md)
keeps that comparison distinct from the unresolved sharp global minimum.

The **[sharp minima for unavoidable 1-local overlap](docs/proof/edge/local-overlap-minima.md)
are exactly `(7,13,8)`**, also in the star-shaped subclass. Every eligible
surface with at most six vertices or at most seven faces has a cut tree
whose connected vertex sectors all have angle at most a full turn. The
proof uses angle accounting and an exact certificate covering 46 incidence
types, 28,277 cut trees, and 68 integer identities. Such a tree can still
have overlaps between distant faces; the sharp global minima remain open.

For the lower bounds, [at most five faces unfold](docs/proof/edge/five-face-convex-lower-bound.md),
and the [bipyramid proof](docs/proof/edge/triangular-bipyramid-unfolding.md)
finds a net among 27 specified trees for every triangular bipyramid. The
[one-exception convexity theorem](docs/proof/edge/one-exception-convexity.md)
also closes sixteen dome families, including flat cases.

The current geometric reductions identify the outstanding global step:
[CF007 reduces to two opposite convex caps](docs/proof/edge/cf007-global-unfolding.md),
with its flat-cap cases settled, and an
[arbitrary convex cube has 54 paired-star candidates](docs/proof/edge/convex-small-families.md)
with explicit support inequalities. Neither reduction proves that a
successful net always exists, so the count of globally open families is unchanged.
An [exact common refinement](docs/proof/edge/stacked-six-vertex-reduction.md)
also reduces four small types to one eight-triangle template with prescribed
uncut diagonals, and proves that every CF004 realization is star-shaped.

For the vertex minimum alone, only **CF004, CF006, CF007, CF008, and
CF009** remain. The [exact real-algebraic reduction](docs/proof/edge/six-vertex-real-algebraic.md)
accounts for all 1,283 original dual trees; its audited compact encoding
shares 1,535 potentially overlapping dual paths. This is an exhaustive
formulation, not a solved feasibility problem.

The latest pen-and-paper results give a
[complete ten-parameter CF007 domain](docs/proof/edge/cf007-complete-coordinate-domain.md),
including its weak boundary, and
[one fixed net for an open nonconvex region](docs/proof/edge/cf007-supported-petal-region.md).
For CF008, [every centered twist of an arbitrary scalene triangular
prism unfolds](docs/proof/edge/cf008-scalene-twisted-prism.md), at any
positive height whenever the surface is embedded. Three parallelogram
panels and explicit corner-angle inequalities prove global separation.
The [equilateral strip theorem](docs/proof/edge/cf008-parallelogram-strip.md)
also permits any prescribed matching of edges to remain uncut.
These are geometric subcase theorems; all five complete six-vertex
incidence families remain open, and `6 <= V_min <= 7` is unchanged.

A stronger intrinsic argument closes the **entire nonnegative-curvature
strata of CF007, CF008, and CF009**, including nonconvex spatial
realizations. An [original universal vertex](docs/proof/edge/nonnegative-universal-vertex.md)
gives the prescribed star cuts for CF007/009. For
[arbitrary CF008](docs/proof/edge/cf008-nonnegative-curvature.md), a
maximum-curvature vertex provides an empty angular region in a classical
star unfolding. Moving one triangular piece into that region restores
the original faces and yields one of 24 original-edge trees. The same
proof gives explicit curvature regions for CF004/006. Any obstruction in
CF007/008/009 must therefore have a negative-curvature vertex; those
remaining cases are not excluded.

The [Lean modules](Ununfoldability/Edge/ConvexFaced.lean) remain **uncompiled
drafts**. They include the exact original-face incidence and connected-graph
obstruction for both new examples, all fourteen coordinate-derived corner
angle bounds and the excessive-sector theorem for the seven-vertex example,
and actual interior overlap for coherent three- and four-face polar fans,
alongside the spanning-tree reduction,
mantle support selection, 27 bipyramid trees, and half-plane gluing.
Constructing the actual new surfaces and deriving the coherent fan form
from arbitrary rigid placements remain geometric Lean obligations. No complete
actual-surface counterexample theorem or sharp global minimum is claimed
from these partial formal components.

```sh
python scripts/edge/convex_faced_seven_vertex_certificate.py
python scripts/edge/convex_faced_eight_certificate.py
python scripts/edge/local_overlap_minima.py
python scripts/edge/convex_faced_minima_census.py --check
```

No Lean, Lake, build, compilation, or kernel audit is part of this continuation.

## Proof outline

- **Edge obstruction.** The reflex base corner forces two cuts, and the apex angles force two more. Connectivity leaves an overlapping fan or a partial development with a point strictly inside both the base and a side triangle. The inequalities hold throughout the longitudinal family. Lean uses a parallel proof by exhaustive dual-tree certificates and a geometric uniqueness argument for rigid attachments. [Pyramid proof](docs/proof/edge/pyramid.pdf)
- **Vertex unfolding of pyramids.** Put the intact base on one side of a supporting line at an exposed vertex. Orient successive side triangles in disjoint strips and join them in boundary order at their original base vertices. [Strip proof](docs/proof/vertex/unfolding.md)
- **Vertex obstruction and lower bound.** In the seven-face example, every hinge connecting the two face groups forces interior overlap, by an angle sum or a crossing under every locally permitted rotation. For the lower bound, every incidence type with at most six faces admits a construction by suitable face strips. [Construction](docs/proof/vertex/seven-face-construction.pdf) · [Lower bound and tables](docs/proof/vertex/six-face-lower-bound.pdf)
- **Vertex and edge count minima.** Every realization with at most nine vertices unfolds. An exhaustive incidence certificate and exact support tables leave 29 geometric models, all resolved by coplanarity, corner, and weak-support arguments. The ten-vertex example therefore attains all three size minima. [Complete proof and replay](docs/proof/vertex/count-minima.md)
- **Component count.** A chain of copies of a vertex obstruction has $12k$ vertices, $18k$ edges, and $6k+2$ maximal planar faces. One group spans the light faces, while each dark group requires a separate piece. Matching layouts give exactly $k+1$ pieces. [Component proof](docs/proof/vertex/components.md)

## Prior work

Akitaya et al. published edge obstructions with six faces or six vertices and posed the five-face and five-vertex cases as Conjecture 9. Their vertex minimum question refers to the published twenty-vertex, twelve-face example of Abel, Demaine, and Demaine. The present manuscript gives the sharper results in the same topological class. [Akitaya et al.](https://doi.org/10.1016/j.comgeo.2021.101857) · [Abel et al.](https://erikdemaine.org/papers/VertexUnunfoldable_CCCG2011/)

Bern et al., Grünbaum, and Lubiw–Lucier address convex-faced surfaces. Barish's independent repository addresses geometric convexity. Demaine et al.'s vertex-unfolding theorem assumes a simplicial surface. [Prior work and provenance](docs/prior-work.md)

## Layout

```text
Ununfoldability.lean        Lean library entry point
Ununfoldability/Edge/       pyramid model, rigid placements, and certificate replay
Ununfoldability/Vertex/     support geometry, count reduction, and finite certificates
Palomar/                    Challenge, Solution, Comparator, and metadata
docs/paper/                 manuscript and LaTeX sources
docs/proof/                 detailed edge and vertex proofs
docs/figures/               illustrations and their sources
data/edge/                  exact rational certificate inputs
scripts/                    Lean audit, synchronization, and arithmetic checks
```

[Repository guide](docs/layout.md)

## Verification

The full minimum theorem is assembled as an **uncompiled draft** in
[Minimum.lean](Ununfoldability/Vertex/Minimum.lean). Its `sharp_minima` declaration
states the three least values `(10,15,7)` for the general vertex-unfolding
predicate on actual embedded polyhedral spheres. The
[current draft report](docs/proof/vertex/current-draft.md) describes the complete
proof chain and exact scope. No Lean, Lake, elaboration, compilation, build,
axiom audit, comparator, or CI was run for this continuation. The commands
below are for later verification.

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=Palomar/comparator.json
```

[Verification guide](docs/verification.md) · [Palomar package](docs/palomar.md) · [Credits](docs/CREDITS.md) · [Apache-2.0 license](LICENSE)

The vertex sources can later be checked separately with
`lake build Ununfoldability.Vertex` and `lake env lean scripts/AuditVertex.lean`.
Separate proof entry points are in [Palomar/VertexSolution.lean](Palomar/VertexSolution.lean).
The [formalization status](docs/proof/vertex/lean-formalization.md) distinguishes
the completed source draft from the unperformed kernel-verification pass.

