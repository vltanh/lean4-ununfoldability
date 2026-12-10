# Proofs of the unfolding results

[Manuscript](../paper/main.pdf) · [Definitions](../definitions.md) · [Results by assumption](../results.md)

## Edge unfolding

- [The five-face pyramid](edge/pyramid.pdf) proves the obstruction, sharp size bounds, perturbation stability, and longitudinal family. [LaTeX](edge/pyramid.tex)
- [Lean geometry](../../Ununfoldability/Edge/RigidPlacement) proves the relation between free rigid placements and the canonical development. [Interval and tree proofs](../../Ununfoldability/Edge) and [certificate data](../../Ununfoldability/Edge/Data) give the real parameter obstruction.
- [Seven vertices and eight convex faces suffice](edge/convex-faced-seven-vertices.md) gives an integer `(7,13,8)` star-shaped obstruction and a short forced-cut-cycle proof.
- [A complete pen-and-paper family proof](edge/convex-faced-seven-vertex-family.md) gives an explicit obstruction for every real `t ≥ 32`, with all seven sectors exceeding `2π + π/8`; no tree enumeration or numerical angle evaluation is needed.
- [Sharp minima for unavoidable local overlap](edge/local-overlap-minima.md) proves that `(7,13,8)` is minimal for excessive angle at a connected vertex sector, with an exact lower-bound certificate on all 46 smaller incidence types.
- [Symmetric eight-face obstruction](edge/convex-faced-eight.md) gives the simpler `(8,14,8)` construction and its four forced detours.
- [Convex-faced minima: current status](edge/convex-faced-minima.md) records the smaller obstructions, the audited literature baseline, and the 31 remaining global families.
- [The remaining six-vertex gluing obstacle](edge/small-global-obstacles.md) gives an exact failure of common supporting-edge gluing and identifies the missing global separation inequalities.
- [CF007's geometric reduction](edge/cf007-global-unfolding.md) replaces nested configurations by opposite convex caps, settles its flat-cap cases, and gives exact remote-overlap witnesses for two locally permissible residual trees; the nonflat global case remains open.
- [Four small families share one constrained refinement](edge/stacked-six-vertex-reduction.md) gives exact retained-diagonal equivalence for CF004/006/007/009 and proves that every CF004 realization is star-shaped; it does not prove universal unfoldability.
- [Convex small families and the cube](edge/convex-small-families.md) states the precise imported unfolding theorems and gives 54 paired-star candidates with complete support inequalities; the required common-support statement remains open.
- [Known nine-face obstruction, exact replay](edge/convex-faced-nine.md) gives explicit rational coordinates and checks all 1,815 dual trees.
- [At most five convex faces unfold](edge/five-face-convex-lower-bound.md) gives the structural lower bound, including flat subdivisions.
- [Every triangular bipyramid unfolds](edge/triangular-bipyramid-unfolding.md) gives a complete two-fan construction among 27 specified cut trees, closing all cases with at most five vertices.
- [Convexity with at most one nontrivalent vertex](edge/one-exception-convexity.md) handles flat subdivisions and closes sixteen additional dome families.
- [Limit of the supported-cap extension](edge/four-face-cap-support-obstruction.md) gives an exact eight-tree counterexample to the proposed stronger support lemma; it is not an unfolding obstruction.


- [Family-by-family global lower-bound ledger](edge/family-by-family.md): the 31 active labels, reflex-edge localization, exact CF004 reductions, and the remaining global obligations.
- [CF004's convex hull and complete nonconvex domain](edge/cf004-hull-and-parameter-reduction.md) proves the tetrahedral-dent description, closes the planar-side stratum, and gives a simpler parameterization of every remaining strict realization.
- [Fixed-hinge and longer-edge selectors are insufficient](edge/cf004-fixed-hinge-obstruction.md) gives exact CF004 examples defeating all nine UV nets and all nine nets chosen by the longer mixed edge. The first example has a separate certified AU net. Neither example is an ununfoldability witness or a family closure.
- [Four nets close an open CF004 region](edge/cf004-obtuse-region.md): two obtuse root angles give opposite half-plane support in both stars.
- [Three nets unfold a CF004 trapezoid/parallelogram subfamily](edge/cf004-trapezoid-subfamily.md): a complete parameter-domain theorem using endpoint support and a corner-wedge separation.
- [The three-net proof extends to slanted quadrilaterals](edge/cf004-directional-three-net.md): explicit polynomial conditions cover both upward and downward top edges, with a horizontal separation argument for the additional downward case.
- [Flat strata of CF011 and CF045 unfold](edge/flat-six-face-strata.md): convexity, genuine-facet merging, and lifting a five-facet dome net to an original-edge tree. Their strict strata remain open.

## Vertex unfolding

- [Convex-faced vertex research](vertex/convex-faced-frontier.md) records the general open question and current positive theorems.
- [Counterexample-focused search](vertex/counterexample-search.md) records 1,287 positive geometric inputs and the unresolved global construction. The [regular-polygon obstruction](vertex/regular-polygon-hinge-obstruction.md) forbids adjacent-port chains for every regular `n`-gon with `n >= 13`; [uniform guards](vertex/uniform-convex-port-obstruction.md) and [small relays](vertex/small-relay-obstruction.md) give further conditional obstructions. None is a closed polyhedral counterexample.
- [Global hinge-conflict reduction](vertex/global-hinge-conflict-reduction.md) covers all connected layouts, including transitive corner coincidences, using [exact continuous-rotation certificates](vertex/universal-leaf-certificate.md). [Replay instructions](../../scripts/vertex/counterexample_search/README.md) distinguish proved local conflicts, positive unfoldings, and abstract relaxation witnesses.
- [Every convex-faced sphere with at most seven faces unfolds](vertex/convex-faced-seven-faces.md): a complete pen-and-paper proof using the [dual classification](vertex/seven-face-dual-classification.md), [contraction transfer](vertex/convex-support-and-contraction.md), and [32 explicit paths](vertex/convex-faced-seven-face-tables.md).
- [The eight-face computer-assisted extension](vertex/convex-faced-eight-faces.md): complete [support models](vertex/convex-support-models.md), a hand [fourteen-type classification](vertex/eight-face-dual-classification.md), and [163 explicit paths](vertex/convex-faced-eight-face-tables.md) covering 21,583,641 conservative assignments.
- [Every convex-faced combinatorial prism unfolds](vertex/convex-faced-prisms.md), with any number of sides and no parallel-cap assumption.
- [At most three convex nontriangular faces always unfold](vertex/convex-faced-three-exceptions.md), including [ring](vertex/convex-faced-three-face-ring.md) and [common-vertex](vertex/convex-faced-three-face-star.md) configurations; a two-patch extension covers another four-exception class.
- [The seven-vertex edge family has a vertex unfolding](vertex/convex-faced-edge-family.md), given by one explicit chain for the entire incidence.
- [Pyramids unfold at vertices](vertex/unfolding.md) proves the general supporting-line strip construction.
- [Seven faces are sufficient](vertex/seven-face-construction.pdf) gives the compact obstruction, the full mixed-hinge argument, and a continuous family. [Coordinates and hinges](vertex/seven-faces.md) · [Geometry](vertex/strengthen-geometry.md) · [LaTeX](vertex/seven-face-construction.tex)
- [Six faces are insufficient](vertex/six-face-lower-bound.pdf) classifies the incidence types and gives the strip and path certificates. [Classification and proof map](vertex/minimum-faces.md) · [Small cases](vertex/small-cases.md) · [Six-face path tables](vertex/strengthen-lower.md) · [Twice-truncated tetrahedron](vertex/double-truncation.md) · [LaTeX](vertex/six-face-lower-bound.tex)
- [The chain requires exactly $k+1$ pieces](vertex/components.md) gives the preserved-hinge argument and the layouts attaining the bound. [Repeated block](vertex/eight-face-block.pdf) · [Block coordinates](vertex/counterexample.md)

The vertex proofs use the geometric arguments and finite tables printed in the proof documents. [Optional exact checks](../verification.md#vertex-proofs)
