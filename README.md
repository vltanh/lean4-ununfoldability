# Edge and vertex ununfoldability of polyhedra

[![Lean Action CI](https://github.com/vltanh/lean4-ununfoldability/actions/workflows/lean_action_ci.yml/badge.svg?branch=main&event=push)](https://github.com/vltanh/lean4-ununfoldability/actions/workflows/lean_action_ci.yml?query=branch%3Amain+event%3Apush)

A concave quadrangular pyramid has no edge unfolding, yet its original faces unfold in one piece when vertex hinges are allowed. It attains the sharp edge-obstruction size bounds for embedded, topologically convex polyhedra. For vertex unfolding, the sharp minima in that class are ten vertices, fifteen edges, and seven faces, and the minimum number of pieces can grow without bound. [Manuscript (PDF)](docs/paper/main.pdf) · [Proofs](docs/proof/README.md)

![Orthographic views of the counterexamples. The five-face pyramid on the left has a notched ochre base. The seven-face polyhedron on the right shows teal quadrilaterals and ochre pentagons.](docs/figures/counterexamples.png)

*On the left, $C$ is the reflex corner of the pyramid's base. On the right, the colors identify the face groups that cannot share a hinge in a vertex unfolding.*

Open [Ununfoldable convex polyhedra](docs/counterexamples.html) locally in a browser to compare edge and vertex unfoldings. Rotate and flatten the illustrated surfaces, the [joined pyramids](docs/counterexamples.html#convex-faced) and [Shiota and Kamata’s convex solid](docs/counterexamples.html#shiota-kamata). Red hatching marks overlapping interiors. Primes distinguish copies of a vertex separated by cuts.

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

Size triples give vertices, edges, and faces, in that order.

| Surface class | Edge unfolding | Vertex unfolding |
| --- | --- | --- |
| Topologically convex | **This project.** A single concave pyramid attains the sharp minima $(5,8,5)$. Lean verifies its rigid edge-tree obstruction and its scaled family. | **This project.** A single surface attains the sharp minima $(10,15,7)$. Lean proves that every surface in the model with at most nine vertices admits a vertex unfolding. For every integer $k\ge1$, the manuscript constructs a polyhedron whose minimum piece count with vertex hinges is $k+1$. [Lean minimum theorem](Ununfoldability/Vertex/Minimum.lean) · [Component proof](docs/proof/vertex/components.md) |
| Convex-faced and topologically convex | Grünbaum's star-shaped example has size $(13,24,13)$, and Bern et al.'s basic spiked tetrahedron has size $(20,42,24)$. Sharp minima remain open. [Grünbaum](https://faculty.washington.edu/moishe/branko/BG244.Nonetpolyhedra.pdf) · [Bern et al.](https://erikdemaine.org/papers/Ununfoldable/) | **Open for general polygonal faces.** The simplicial theorem covers surfaces with triangular original faces. [Demaine et al. (2002)](https://erikdemaine.org/papers/VertexUnfolding_SoCG2002/) |
| Geometrically convex | Barish's Lean-verified triangulated counterexample to Dürer's conjecture has size $(276,822,548)$. Sharp minima remain open. [Barish](https://github.com/RBarish-UTokyo/Durer-Counterexample-Lean4/blob/02aa6aaba1/README.md) | **Open for general polygonal facets.** The simplicial theorem covers convex polyhedra with triangular facets. [Demaine et al. (2002)](https://erikdemaine.org/papers/VertexUnfolding_SoCG2002/) |

A vertex-ununfoldable surface with fifteen edges or seven faces attains all the vertex-unfolding minima and has degree three at every vertex. [Cubic equality case](Palomar/Vertex/TopologicallyConvex/Solution.lean)

[Detailed results](docs/results.md) · [Sources and open questions](docs/prior-work.md)

## Palomar

| Topologically convex package | Lean files | Submission files |
| --- | --- | --- |
| Edge | [Challenge](Palomar/Edge/TopologicallyConvex/Challenge.lean) · [Solution](Palomar/Edge/TopologicallyConvex/Solution.lean) | [Comparator](Palomar/Edge/TopologicallyConvex/comparator.json) · [Metadata](Palomar/Edge/TopologicallyConvex/formalization.yaml) |
| Vertex | [Challenge](Palomar/Vertex/TopologicallyConvex/Challenge.lean) · [Solution](Palomar/Vertex/TopologicallyConvex/Solution.lean) | [Comparator](Palomar/Vertex/TopologicallyConvex/comparator.json) · [Metadata](Palomar/Vertex/TopologicallyConvex/formalization.yaml) |

The Edge package compares `edgeCounterexample` for the integer-coordinate pyramid and `family_edgeCounterexample` for the family obtained by mapping each vertex $(x,y,z)$ to $(x,\sqrt r\,y,\sqrt r\,z)$ for real $0<r\le1$. [Edge statement correspondence](docs/definitions.md#conventional-unfoldings)

The Vertex package compares `smallSurfaceVertexUnfolding`, `sharpMinima`, `sharpExample`, and `cubicEqualityCase` in the embedded polyhedral-sphere model. [Palomar guide](docs/palomar.md)

## Proof outline

- **Edge obstruction.** The reflex base corner forces two cuts, and the apex angles force two more. Connectivity leaves an overlapping fan or a partial development with a point strictly inside both the base and a side triangle. The inequalities hold throughout the longitudinal family. Lean uses a parallel proof by exhaustive dual-tree certificates and a geometric uniqueness argument for rigid attachments. [Pyramid proof](docs/proof/edge/pyramid.pdf)
- **Vertex unfolding of pyramids.** Put the intact base on one side of a supporting line at an exposed vertex. Orient successive side triangles in disjoint strips and join them in boundary order at their original base vertices. [Strip proof](docs/proof/vertex/unfolding.md)
- **Vertex obstruction.** In the seven-face example, every hinge connecting the two face groups forces interior overlap, by an angle sum or a crossing under every locally permitted rotation. The example attains the vertex, edge, and face minima simultaneously. [Construction](docs/proof/vertex/seven-face-construction.pdf)
- **Sharp vertex-unfolding minima.** An exhaustive incidence certificate covers surfaces with at most nine vertices. Exact support tables reduce vertex unfolding of their geometric realizations to coplanarity, corner, and weak-support arguments. For the face lower bound in `sharpMinima`, Euler's formula $V-E+F=2$ and the vertex degree bound $3V\le 2E$ give $V+4\le 2F$. A surface with at most six faces has at most eight vertices and unfolds by the nine-vertex theorem. Every obstruction therefore has at least seven faces. The six-face classification and strip tables give a separate informal argument. [Lean proof](Ununfoldability/Vertex/Minimum.lean) · [Count-minima research note](docs/proof/vertex/count-minima.md) · [Six-face classification and tables](docs/proof/vertex/six-face-lower-bound.pdf)
- **Component count.** A chain of copies of a vertex obstruction has $12k$ vertices, $18k$ edges, and $6k+2$ maximal planar faces. One connected piece spans the light faces, and each dark group requires its own piece. [Component proof](docs/proof/vertex/components.md)

## Prior work

Akitaya et al. published edge obstructions with six faces or six vertices and posed the five-face and five-vertex cases as Conjecture 9. Their vertex minimum question refers to the published twenty-vertex, twelve-face example of Abel, Demaine, and Demaine. The present manuscript gives the sharper results in the same topological class. [Akitaya et al.](https://doi.org/10.1016/j.comgeo.2021.101857) · [Abel et al.](https://erikdemaine.org/papers/VertexUnunfoldable_CCCG2011/)

Bern et al. and Grünbaum address convex-faced surfaces. Barish addresses geometric convexity in an independent Palomar entry. Demaine et al.'s vertex-unfolding theorem assumes a simplicial surface. [Prior work and provenance](docs/prior-work.md)

## Layout

```text
Ununfoldability.lean                Lean library entry point
Ununfoldability/Edge/               pyramid model, rigid placements, and certificate replay
Ununfoldability/Vertex/             support geometry, count reduction, and finite certificates
Palomar/Edge/TopologicallyConvex/   edge unfolding package
Palomar/Vertex/TopologicallyConvex/ vertex unfolding package
docs/paper/                         manuscript and LaTeX sources
docs/proof/                         detailed edge and vertex proofs
docs/figures/                       illustrations and their sources
data/edge/                          exact rational certificate inputs
data/vertex/                        finite incidence and support certificate inputs
scripts/                            Lean audit, synchronization, and arithmetic checks
```

[Repository guide](docs/layout.md)

## Verification

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=Palomar/Edge/TopologicallyConvex/comparator.json
lake env lake comparator --config=Palomar/Vertex/TopologicallyConvex/comparator.json
```

[Verification guide](docs/verification.md) · [Credits](docs/CREDITS.md) · [Apache-2.0 license](LICENSE)
