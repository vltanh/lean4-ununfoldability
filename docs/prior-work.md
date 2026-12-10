# Prior work and open questions

[Back to the README](../README.md) · [Project results](results.md)

## Topological convexity, concave faces permitted

**Published edge bounds.** Akitaya, Demaine, Eppstein, Tachi, and Uehara give a six-vertex example and a six-face example. Their published Conjecture 9 asserts edge unfoldability when either count is below six, and their discussion isolates quadrangular pyramids and triangular bipyramids. The concave-base pyramid in this project falls in their class and disproves the conjecture. The lower bound uses the edge unfoldability of tetrahedra. [Akitaya et al. (2022), `4](https://doi.org/10.1016/j.comgeo.2021.101857) · [Demaine and O'Rourke, 2025 update](https://www.gfalop.org/updates/22.4.pdf) · [Pyramid proof](proof/edge/pyramid.pdf)

**Published vertex obstruction.** Abel, Demaine, and Demaine construct a vertex-ununfoldable example with twenty vertices and twelve faces. Their argument separates two face groups. Akitaya et al. ask about minimality. The seven-face obstruction here uses the two-group principle with a different geometry. The project's matching lower bound is a classification and construction for the small incidence types; the full `(10,15,7)` theorem now has an assembled **uncompiled** Lean draft. This is not a claim of kernel acceptance or published independent verification. [Abel et al. (2011)](https://erikdemaine.org/papers/VertexUnunfoldable_CCCG2011/) · [Akitaya et al. (2022), §5](https://doi.org/10.1016/j.comgeo.2021.101857) · [Current draft status](proof/vertex/current-draft.md)

**Unbounded pieces.** Demaine, Demaine, and Eppstein publish edge-unfolding obstructions that require arbitrarily many pieces, including stacked examples with triangular faces. The chain in this project permits vertex hinges, keeps every original face intact, and determines the exact number of pieces for its family. [Demaine et al. (2020)](https://erikdemaine.org/papers/VeryUnunfoldable_CCCG2020/) · [Component proof](proof/vertex/components.md)

## Convex-faced topologically convex surfaces

**Published edge obstructions.** Bern et al. construct closed convex-faced edge obstructions using spiked tetrahedra. Grünbaum constructs a star-shaped convex-faced example with thirteen faces and conjectures minimality in that subclass. **Lubiw and Lucier improve the bound to nine convex faces**, and Lucier's 2006 thesis supplies a noncoplanar star-shaped example with counts `(8,15,9)`. The older thirteen-face target is therefore obsolete in the present model. Some later summaries still quote thirteen; the [literature audit](proof/edge/convex-faced-minima.md) records the discrepancy. The exact convex-faced size minima remain unresolved here. [Bern et al. (2003)](https://doi.org/10.1016/S0925-7721(02)00091-3) · [Grünbaum (2002)](https://faculty.washington.edu/moishe/branko/BG244.Nonetpolyhedra.pdf) · [Lubiw–Lucier](https://cs.uwaterloo.ca/~alubiw/papers/localunf.pdf) · [Lucier thesis, §4.4](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/a6fcf674-1587-4f72-a74f-ca50ece1d230/content)

**This continuation.** The new [integer `(7,13,8)` construction](proof/edge/convex-faced-seven-vertices.md)
improves all three counts of the audited `(8,15,9)` construction. Its seven
local angle constraints force three internally disjoint cut paths around a
triangle, and hence a forbidden cut cycle. The [symmetric `(8,14,8)` example](proof/edge/convex-faced-eight.md)
has a related four-path proof. Both are embedded, star-shaped, and strictly
convex-faced, with no coplanar adjacent faces. The local-overlap method has
precedents in the works above; an exhaustive novelty-priority claim is not
made. The known nine-face obstruction also has an
[independent exact replay](proof/edge/convex-faced-nine.md).

The [parameterized family proof](proof/edge/convex-faced-seven-vertex-family.md)
gives a different realization of the same seven-vertex incidence for every
real `t ≥ 32`. Its angle estimates use one uniform direction bound and give
a margin greater than `π/8` above a full turn in each of the seven sectors.
This is a simpler independent existence proof, not a further count improvement.

The continuation also proves the **[sharp minima for unavoidable 1-local
overlap](proof/edge/local-overlap-minima.md): seven vertices, thirteen edges,
and eight faces**. The lower bound covers all convex-faced, topologically
convex spheres; the example is star-shaped, so the same local minima hold
in that subclass. This answers the local size question only. It does not
exclude smaller obstructions caused by global overlaps.

The [five-face lower bound](proof/edge/five-face-convex-lower-bound.md) and
[triangular-bipyramid proof](proof/edge/triangular-bipyramid-unfolding.md)
give `6 ≤ V_min ≤ 7`, `10 ≤ E_min ≤ 13`, and `6 ≤ F_min ≤ 8`.
The sharp global minima remain open; the active finite incidence reduction
has 31 unresolved geometric families. Neither incidence enumeration nor
the absence of a local angle obstruction proves global unfoldability.

**Published simplicial theorem.** Demaine, Eppstein, Erickson, Hart, and O'Rourke give a vertex unfolding of every connected simplicial 2-manifold. Each triangle is an original face in that theorem. A triangulation of a polygonal face introduces internal edges and may introduce vertices. Those cuts and hinges are outside the intact-face problem. Existence of a convex-faced vertex obstruction is open. [Demaine et al. (2002)](https://erikdemaine.org/papers/VertexUnfolding_SoCG2002/) · [Open Problems Project, Problem 42](https://topp.openproblem.net/p42)

## Geometrically convex polyhedra

**External Lean claim.** Barish's pinned repository gives a claimed convex counterexample with triangular facets and reports local acceptance by Lean and independent kernels. Its README explicitly says that official Palomar verification has not been performed. This continuation read that status but did not audit or execute the external proof, so it should not be described here as an independently verified or officially registered solution. It is separate from the small convex-faced minimum problem studied in this repository. [Barish, pinned README and checking status](https://github.com/RBarish-UTokyo/Durer-Counterexample-Lean4/blob/02aa6aaba1/README.md)

**Open vertex question.** A valid simplicial counterexample to edge unfolding would still have a vertex unfolding by the simplicial theorem. The universal vertex-unfolding question for general geometrically convex polyhedra with intact polygonal facets remains separate. [Simplicial theorem](https://erikdemaine.org/papers/VertexUnfolding_SoCG2002/) · [Open Problems Project, Problem 42](https://topp.openproblem.net/p42)
