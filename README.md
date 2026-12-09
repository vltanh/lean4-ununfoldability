# Small ununfoldable polyhedra

Two explicit constructions in the class of embedded, topologically convex
polyhedra, allowing concave original faces:

| Result | Vertices | Edges | Faces | Proof status |
| --- | ---: | ---: | ---: | --- |
| No edge unfolding | **5** | **8** | **5** | Hand proof and uncompiled Lean draft; sharp size minima |
| No vertex unfolding | **10** | **15** | **7** | Hand proof; **sharp face minimum**; vertex and edge minima open; no Lean |

The edge construction addresses Conjecture 9 of
[Akitaya et al. (2022)](https://doi.org/10.1016/j.comgeo.2021.101857).
The vertex result answers the face-minimum question in Section 5 of that
paper: **seven faces are necessary and sufficient**. The published example
recorded there has 20 vertices and 12 faces.

**Lean status for the edge result: uncompiled draft.** The proof scripts contain no admissions in
the Solution or its dependencies. Lean, Lake, CI, Comparator, and independent
kernels have not been run. This is a package prepared for Palomar review, not
a verified or registered Palomar result. The new vertex result is entirely
pen-and-paper and is not part of the selected Lean declarations.

## Seven faces: the sharp vertex-ununfoldability minimum

Let \(e_1,e_2,e_3\) be the coordinate unit vectors. The ten vertices are

\[
P=(10,10,10),\qquad
X_i=5e_i-5(1,1,1),\qquad
Y_i=-2e_i,\qquad C_i=-11e_i.
\]

The [construction paper](paper/vertex_strengthening.pdf) gives all seven
face cycles and a complete geometric proof. The solid is the union of two
convex tetrahedra. Its boundary is an embedded, star-shaped sphere with
three concave quadrilaterals, three concave pentagons, and one triangle.
Its incidence structure is that of a cube with one vertex truncated.

![The ten-vertex, seven-face construction.](diagrams/vertex_smaller_counterexample.png)

Color the quadrilaterals light and the other four faces dark. An exact
angle comparison excludes each light–dark hinge at an \(X_i\). At each
\(Y_i\), every remaining rotation forces an actual pentagon edge to cross
the strict interior of the quadrilateral. Reflection symmetry covers the
other orientation. Hence no original connection between the two groups
can survive without overlap. The proof also gives a continuous family.

For the matching lower bound, the [minimum-face paper](paper/vertex_minimum_faces.pdf)
classifies all seven six-face incidence types and constructs a vertex
unfolding for every geometric realization, including concave faces and
flat corners. Complete supporting-pair tables and strip paths are printed
in the proof. They are finite hand-checkable certificates; no search
program or unprinted computation is a proof premise.

Together with the smaller positive cases, this gives

\[
\boxed{F_{\min}=7},\qquad
\boxed{7\le V_{\min}\le10},\qquad
\boxed{12\le E_{\min}\le15}.
\]

These are separate minima over embedded, topologically convex polyhedra
with their original faces intact. Exact vertex and edge minima remain
open. The examples have concave faces and do not address the convex-faced
vertex-unfolding question. **No Lean was written or run for these results.**

## An exact, unbounded number of unfolding pieces

Let \(\nu(S)\) count the fewest connected components of a nonoverlapping
placement joined only through retained original hinges. For every integer
\(k\ge1\), the paper constructs a polyhedron \(S_k\) satisfying

\[
\boxed{V(S_k)=12k,\quad E(S_k)=18k,\quad F(S_k)=6k+2,\quad
\nu(S_k)=k+1.}
\]

The proof gives both a lower bound and explicit layouts attaining it.
Every vertex has degree three, and coplanar pieces are merged into maximal
faces before counting. Thus the required number of pieces is unbounded
and grows linearly with the face count in this family. The
[component proof](docs/VERTEX_COMPONENTS.md) uses the earlier
[twelve-vertex, eight-face example](paper/vertex_ununfoldability.pdf) as a
local building block; that example and its complete proof remain available.

## Five faces: no edge unfolding

For every real `n ≥ 1`, take

\[
A=(0,0,0),\quad B=(35n,0,0),\quad C=(29n,1,0),\quad
D=(100n,7,0),\quad P=(37n,1,3).
\]

The faces are the **single intact quadrilateral `ABCD`** and the four triangles
`PAB`, `PBC`, `PCD`, and `PDA`. The base diagonal `AC` is used only for interior
tests; it is never an allowed cut or a sixth face.

The [paper](paper/pyramid.pdf) gives an elementary proof. The reflex corner
forces two cuts; an excessive apex angle forces further cuts; every remaining
possibility contains either an excessive-angle fan or a specific interior
overlap. For `n=1`, the latter has the exact rational witness `(37,2)`.

![The two local obstructions and an exact overlap witness.](diagrams/edge_obstruction.png)

The paper also proves that four vertices or four faces cannot suffice:
the object would be a tetrahedron, which has a nonoverlapping petal net.
Consequently the example gives the sharp minima `V=5`, `E=8`, `F=5` in the
stated class. That global minimum-size argument is in the mathematical paper;
it is not a conclusion of the selected Lean declarations.

## Edge versus vertex unfolding

**The five-face pyramids are vertex-unfoldable.** More generally, every pyramid over a
simple polygonal base admits a vertex unfolding that preserves the whole base.
Place the base to the left of a supporting line, then place its side triangles
in successive disjoint vertical strips, joined at the original base vertices:

\[
Q\;{-}_{A}\;PAB\;{-}_{B}\;PBC\;{-}_{C}\;PCD\;{-}_{D}\;PDA.
\]

The final face has a separate copy of `A`. The result remains connected through
point contacts. It follows from the triangle-strip lemma of
[Demaine et al., SoCG 2002](https://erikdemaine.org/papers/VertexUnfolding_SoCG2002/paper.pdf).
The [full construction](docs/VERTEX_UNFOLDING.md) includes exact formulas and
explains why the nontriangular base stays intact.

![Vertex unfolding of the original five faces.](diagrams/vertex_unfolding.png)

## What the Lean draft states

The two declarations selected by [comparator.json](comparator.json) are:

```lean
theorem edgeCounterexample : ¬ RigidEdgeUnfoldable 1

theorem family_edgeCounterexample (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    ¬ RigidEdgeUnfoldable r
```

`RigidEdgeUnfoldable` quantifies over **arbitrary real planar face coordinates**
subject to the original lengths, shared hinge endpoints, and compatible
outward sides. It does not assume the canonical coordinate formulas. The base
is fixed by a global normalization, and a retained dual spanning tree specifies
the connected hinges.

The physical coordinates are `(x,√r·y,√r·z)`. Setting `r=1/n²` and uniformly
scaling by `n` gives the displayed longitudinal family. The additional theorem
`stretched_edgeCounterexample` records this parameterization.

The proof uses:

1. A complete finite enumeration of all **45** dual spanning trees.
2. A geometric uniqueness theorem deriving each outward rigid attachment from
   its edge lengths and side, then identifying every free rigid tree net with
   its canonical development.
3. Rational interval arithmetic, with proved soundness for multiplication,
   division, square roots, and outward rounding.
4. **578 closed parameter intervals covering `[0,1]`**, each carrying a strict
   common-interior-point witness for all 45 trees: **26,010 tree/interval cases**.
5. A real interval-cover theorem, giving every `0 < r ≤ 1`, rather than a finite
   sample of parameters. The normalized `r=0` calculation is not a physical
   counterexample.

All data needed by the proof are committed in Lean. Ordinary `decide` checks
finite assertions; there is no `native_decide`, external oracle, runtime JSON
load, or Python dependency in the proof. The only deliberate `sorry` holes are
the two statements in the independent [Challenge](Challenge.lean).

The [statement-fidelity audit](docs/STATEMENT_FIDELITY.md) explains the model
precisely. The selected declarations formalize the explicit free rigid
tree-placement obstruction. A generic theory of embedded polyhedral spheres,
the global four-face lower bound, perturbation stability, and the vertex
unfolding construction are provided mathematically, rather than claimed as
additional Lean theorems.

## Files and verification

| Location | Contents |
| --- | --- |
| [paper/vertex_strengthening.pdf](paper/vertex_strengthening.pdf), [LaTeX](paper/vertex_strengthening.tex), [Markdown](paper/vertex_strengthening.md) | Ten-vertex/seven-face example, continuous family, and exact unbounded component count |
| [paper/vertex_minimum_faces.pdf](paper/vertex_minimum_faces.pdf), [LaTeX](paper/vertex_minimum_faces.tex), [Markdown](paper/vertex_minimum_faces.md) | Sharp seven-face minimum: complete classification, geometric lemmas, and printed strip certificates |
| [docs/VERTEX_MINIMUM_FACES.md](docs/VERTEX_MINIMUM_FACES.md) | Lower-bound overview and links to every case proof |
| [docs/VERTEX_COMPONENTS.md](docs/VERTEX_COMPONENTS.md) | Exact all-\(k\) component theorem and matching layouts |
| [paper/vertex_ununfoldability.pdf](paper/vertex_ununfoldability.pdf), [LaTeX](paper/vertex_ununfoldability.tex) | Earlier twelve-vertex/eight-face construction, retained as the component-family building block |
| [docs/VERTEX_COUNTEREXAMPLE.md](docs/VERTEX_COUNTEREXAMPLE.md) | Main vertex obstruction, with links to geometry and positive-theorem notes |
| [paper/pyramid.pdf](paper/pyramid.pdf), [LaTeX](paper/pyramid.tex) | Hand proof, unbounded family, sharp minima, vertex construction, literature |
| [Challenge.lean](Challenge.lean), [Solution.lean](Solution.lean) | Independent statement and proof entry points |
| [Ununfoldability](Ununfoldability) | Geometric definitions, bridge, checker, finite cover, embedded data |
| [docs/PALOMAR.md](docs/PALOMAR.md) | Pinned policy, environment, metadata, and deferred checks |
| [research](research) | Optional generators and independent exact-arithmetic replay |
| [docs/VERIFICATION.md](docs/VERIFICATION.md) | What was actually checked, with explicit limits |

The environment is pinned to Lean `v4.36.0` and the matching canonical Mathlib
commit. All dependencies have fixed Git revisions. The repository uses
Apache-2.0. No automatic CI workflow is installed, following the request to
leave Lean uncompiled.

To replay the independent rational computation, run from the repository root:

```sh
python research/generate_family_certificate.py --verify
```

This replay passed all 26,010 cases. It does not substitute for compiling Lean.

Optional checks of the new vertex coordinates and the printed finite tables
use only Python's standard library:

```sh
python research/vertex_smaller_integer_check.py
python research/vertex_lower_hand_tables_check.py
python research/vertex_double_truncation_check.py
```

These are independent audits of the written hand proof, not proof dependencies.

## Literature scope

The edge target is **Conjecture 9 of the 2022 paper**. The vertex target is
the **minimum-size question in its Section 5**. The corresponding
MathWorld topic entries are [Net](https://mathworld.wolfram.com/Net.html) and
[Unfolding](https://mathworld.wolfram.com/Unfolding.html); they do not separately
state these minimum-size questions. Both constructions have concave faces and
do not address the convex Dürer/Shephard question.

The construction and proof have been checked by coordinated agents and exact
arithmetic, but have not received independent human expert review. No priority,
publication, successful Lean build, or registry acceptance is asserted.
