# Prior work and open questions

[Back to the README](../README.md) · [Project results](results.md)

## Topological convexity, concave faces permitted

**Published edge bounds.** Akitaya, Demaine, Eppstein, Tachi, and Uehara give a six-vertex example and a six-face example. Their published Conjecture 9 asserts edge unfoldability when either count is below six, and their discussion isolates quadrangular pyramids and triangular bipyramids. The concave-base pyramid in this project falls in their class and disproves the conjecture. The lower bound uses the edge unfoldability of tetrahedra. [Akitaya et al. (2022), §4](https://doi.org/10.1016/j.comgeo.2021.101857) · [Demaine and O'Rourke, 2025 update](https://www.gfalop.org/updates/22.4.pdf) · [Pyramid proof](proof/edge/pyramid.pdf)

**Vertex obstruction minima.** Abel, Demaine, and Demaine construct a vertex-ununfoldable example with twenty vertices and twelve faces. Their argument separates two face groups, a principle also used by the seven-face obstruction. Akitaya et al. ask about minimality. An embedded topologically convex polyhedron with intact original faces requires at least ten vertices and fifteen edges to obstruct vertex unfolding in the stated model, which permits concave faces and marked flat corners. The seven-face example attains both bounds. The manuscript’s account of the open question refers to the period before the count-minima result of 9 December 2026. [Abel et al. (2011)](https://erikdemaine.org/papers/VertexUnunfoldable_CCCG2011/) · [Akitaya et al. (2022), §5](https://doi.org/10.1016/j.comgeo.2021.101857) · [Count-minima result](proof/vertex/count-minima.md#1-the-sharp-minima) · [Manuscript](paper/main.pdf)

**Unbounded pieces.** Demaine, Demaine, and Eppstein publish edge-unfolding obstructions that require arbitrarily many pieces, including stacked examples with triangular faces. The chain in this project permits vertex hinges, keeps every original face intact, and determines the exact number of pieces for its family. [Demaine et al. (2020)](https://erikdemaine.org/papers/VeryUnunfoldable_CCCG2020/) · [Component proof](proof/vertex/components.md)

## Convex-faced topologically convex surfaces

**Published edge obstructions.** Bern et al. construct closed convex-faced edge obstructions using spiked tetrahedra. Grünbaum constructs a star-shaped convex-faced example with thirteen faces and conjectures minimality in the star-shaped convex-faced class. This conjecture concerns that subclass. The sharp size bounds for the full convex-faced class remain open. [Bern et al. (2003)](https://doi.org/10.1016/S0925-7721(02)00091-3) · [Grünbaum (2002)](https://faculty.washington.edu/moishe/branko/BG244.Nonetpolyhedra.pdf)

**Published simplicial theorem.** Demaine, Eppstein, Erickson, Hart, and O'Rourke give a vertex unfolding of every connected simplicial 2-manifold. Each triangle is an original face in that theorem. A triangulation of a polygonal face introduces internal edges and may introduce vertices. Those cuts and hinges are outside the intact-face problem. Existence of a convex-faced vertex obstruction is open. [Demaine et al. (2002)](https://erikdemaine.org/papers/VertexUnfolding_SoCG2002/) · [Open Problems Project, Problem 42](https://topp.openproblem.net/p42)

## Geometrically convex polyhedra

**Registered Lean result.** Barish gives explicit convex polyhedra with triangular facets and no edge unfolding. One construction uses a rational polyhedron and a sufficiently strong vertical squeeze that preserves convexity. The formal result is an independent Palomar entry, with a checked Lean artifact and exact finite certificates. It refutes the universal edge-unfoldability assertion known as Dürer's conjecture. It gives an upper bound on the minimum size of a convex edge obstruction. [Barish, pinned Lean development](https://github.com/RBarish-UTokyo/Durer-Counterexample-Lean4/tree/02aa6aaba1) · [Palomar entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000021&version=2)

**Open vertex question.** Barish's example has a vertex unfolding by the simplicial theorem. The universal vertex-unfolding question for general geometrically convex polyhedra with intact polygonal facets remains open. [Simplicial theorem](https://erikdemaine.org/papers/VertexUnfolding_SoCG2002/) · [Open Problems Project, Problem 42](https://topp.openproblem.net/p42)
