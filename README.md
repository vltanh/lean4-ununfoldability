# Edge and vertex ununfoldability of polyhedra

Cut along a polyhedron's original edges and lay its faces flat. An **edge unfolding** keeps the faces connected along edges. A **vertex unfolding** can also connect faces at original vertices. In both cases, each original face stays intact and the planar face interiors are pairwise disjoint.

For embedded, topologically convex polyhedra that may have concave faces, the smallest edge obstruction is a five-face pyramid. The same pyramid has a vertex unfolding. The sharp face minimum for a vertex obstruction is seven. Even with vertex hinges, there is no uniform bound on the number of pieces required. [Manuscript (PDF)](docs/paper/main.pdf) · [LaTeX source and proofs](docs/paper/README.md)

![A vertex unfolding of the concave quadrangular pyramid, with the intact quadrilateral base and the side triangles in consecutive strips.](diagrams/vertex_unfolding.png)

*The base and side triangles of the edge-ununfoldable pyramid meet at $A,B,C,D$ in the vertex unfolding.*

## Unfoldability by convexity class

**Topologically convex** means that the embedded surface has the vertex, edge, and face incidences of a convex polyhedron. **Convex-faced** additionally requires every original polygonal face to be convex. **Geometrically convex** means that the surface bounds a convex solid. The table takes the last two classes within the topologically convex class.

| Class | Edge unfolding | Vertex unfolding |
| --- | --- | --- |
| Topologically convex, concave faces allowed | Sharp minima of five vertices, eight edges, and five faces. The same pyramid attains all three. [Pyramid proof](paper/pyramid.pdf) | Sharp minimum of seven faces. The minimum vertex and edge counts satisfy $7\le V_{\min}\le10$ and $12\le E_{\min}\le15$. [Construction](paper/vertex_strengthening.pdf) · [Lower bound](paper/vertex_minimum_faces.pdf) |
| Convex-faced | Counterexamples include the spiked tetrahedra of Bern et al. [Convex-faced obstructions](https://erikdemaine.org/papers/Ununfoldable/) | Every triangulated surface in the class has a vertex unfolding. The question for general convex polygonal faces is open. [Simplicial theorem](https://erikdemaine.org/papers/VertexUnfolding_SoCG2002/) · [Open Problems Project, Problem 42](https://topp.openproblem.net/p42) |
| Geometrically convex | Barish gives a geometrically convex counterexample to Dürer's conjecture. [Lean development](https://github.com/RBarish-UTokyo/Durer-Counterexample-Lean4) | Barish's example admits a vertex unfolding by the simplicial theorem. The question for general convex polyhedra with intact polygonal facets is open. [Simplicial theorem](https://erikdemaine.org/papers/VertexUnfolding_SoCG2002/) · [Open Problems Project, Problem 42](https://topp.openproblem.net/p42) |

## Edge unfolding

The base is the quadrilateral $ABCD$, with $C$ a reflex vertex. Two base edges must be cut at $C$, and the angles at the apex force cuts along at least two side edges. Connectivity then leaves a choice between an overlapping fan at the apex and a development that overlaps the base. Longitudinal stretching by any real factor $n\ge1$ preserves the obstruction. [Geometric proof](paper/pyramid.pdf) · [Akitaya et al., Conjecture 9](https://doi.org/10.1016/j.comgeo.2021.101857)

Lean identifies each rigid tree net with a canonical development. Exact rational interval certificates give a strict interior overlap for every tree throughout the parameter range.

| Declaration in [Palomar.Solution](Palomar/Solution.lean) | Statement |
| --- | --- |
| `UnunfoldabilityChallenge.edgeCounterexample` | The integer-coordinate pyramid has no nonoverlapping rigid edge-tree net. |
| `UnunfoldabilityChallenge.family_edgeCounterexample` | The rigid edge-tree obstruction holds for every real parameter $0<r\le1$, where the transverse coordinates scale by $\sqrt r$. |

The mathematical proof connects the rigid tree model with conventional edge unfoldings. Embeddedness, sharp size minima, and perturbation stability are established in the manuscript proof. [Statement correspondence](docs/STATEMENT_FIDELITY.md)

## Vertex unfolding

A strip construction unfolds every polygonal pyramid at vertices, including the edge counterexample. The seven-face vertex obstruction partitions its faces into two groups. Every original hinge joining the groups forces overlap, including at vertices where a local angle test permits some rotations. The face lower bound unfolds every incidence type with at most six faces using strips with supporting vertices. [Construction and component theorem](paper/vertex_strengthening.pdf) · [Lower-bound proof and tables](paper/vertex_minimum_faces.pdf)

For each positive integer $k$, a chain with $12k$ vertices, $18k$ edges, and $6k+2$ maximal planar faces requires exactly $k+1$ connected components in an intact-face vertex placement. The vertex results are mathematical proofs. [Vertex proof index](docs/paper/README.md#proofs)

## Verification

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=Palomar/comparator.json
```

[Lean edge library](Ununfoldability/Edge.lean) · [Challenge](Palomar/Challenge.lean) · [Verification](docs/VERIFICATION.md) · [Palomar metadata](Palomar/formalization.yaml) · [Credits](docs/CREDITS.md)
