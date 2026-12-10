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

Sharp minima are listed in vertex, edge, and face order.

### Edge unfolding

| Prior results | Our contribution |
| --- | --- |
| Akitaya et al. gave six-vertex and six-face obstructions and conjectured edge unfoldability below either bound. [Akitaya et al.](https://doi.org/10.1016/j.comgeo.2021.101857) | A single concave pyramid attains the sharp minima $(5,8,5)$ for topologically convex polyhedra. Lean verifies its rigid edge-tree obstruction and its scaled family. [Pyramid proof](docs/proof/edge/pyramid.pdf) · [Lean Solution](Palomar/Edge/TopologicallyConvex/Solution.lean) |

Bern et al.'s spiked tetrahedra and Grünbaum's star-shaped example have convex original faces. Barish's Lean-verified counterexample to Dürer's conjecture is geometrically convex. The sharp edge-obstruction minima remain open in both classes. [Prior work](docs/prior-work.md)

### Vertex unfolding

| Problem | Prior results | Our contribution |
| --- | --- | --- |
| Smallest obstruction | Abel, Demaine, and Demaine gave a vertex obstruction with twenty vertices and twelve faces. Akitaya et al. asked about minimality. [Abel et al.](https://erikdemaine.org/papers/VertexUnunfoldable_CCCG2011/) · [Akitaya et al.](https://doi.org/10.1016/j.comgeo.2021.101857) | A single topologically convex surface attains the sharp minima $(10,15,7)$. Lean proves that every surface in the model with at most nine vertices admits a vertex unfolding. [Lean minimum theorem](Ununfoldability/Vertex/Minimum.lean) |
| Unfolding pieces | Demaine, Demaine, and Eppstein gave examples that require arbitrarily many pieces for edge unfolding. [Demaine et al.](https://erikdemaine.org/papers/VeryUnunfoldable_CCCG2020/) | For each integer $k\ge1$, the chain construction requires exactly $k+1$ pieces even with vertex hinges. [Component proof](docs/proof/vertex/components.md) |

A vertex-ununfoldable surface with fifteen edges or seven faces attains all the vertex-unfolding minima and has degree three at every vertex. [Cubic equality case](Palomar/Vertex/TopologicallyConvex/Solution.lean)

The simplicial theorem guarantees vertex unfoldings for triangular original faces. With general polygonal faces kept intact, vertex unfoldability remains open for convex-faced and geometrically convex polyhedra. [Simplicial theorem](https://erikdemaine.org/papers/VertexUnfolding_SoCG2002/) · [Open questions](docs/prior-work.md)

[Detailed results](docs/results.md)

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
- **Vertex obstruction and lower bound.** In the seven-face example, every hinge connecting the two face groups forces interior overlap, by an angle sum or a crossing under every locally permitted rotation. For the lower bound, every incidence type with at most six faces admits a construction by suitable face strips. [Construction](docs/proof/vertex/seven-face-construction.pdf) · [Lower bound and tables](docs/proof/vertex/six-face-lower-bound.pdf)
- **Vertex and edge count minima.** An exhaustive incidence certificate covers the original cell decompositions of surfaces with at most nine vertices. Exact support tables reduce vertex unfolding of their geometric realizations to coplanarity, corner, and weak-support arguments. The ten-vertex example attains the vertex, edge, and face minima simultaneously. [Count-minima proof](docs/proof/vertex/count-minima.md)
- **Component count.** A chain of copies of a vertex obstruction has $12k$ vertices, $18k$ edges, and $6k+2$ maximal planar faces. One group spans the light faces, while each dark group requires a separate piece. Matching layouts give exactly $k+1$ pieces. [Component proof](docs/proof/vertex/components.md)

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
