# Convex-faced vertex unfolding: research frontier

Research continuation, 10 December 2026. Pen-and-paper proofs first; no new
Lean formalization or compilation is claimed.

## Target

Does every embedded, topologically convex polyhedral sphere with convex
original polygonal faces admit a vertex unfolding keeping those faces intact?

The solid may be nonconvex. A successful layout must have disjoint face
interiors, remain connected through original edge or vertex incidences, and
respect the noncrossing cyclic connections at every source vertex. Boundary
contacts and separated copies of original vertices are allowed. This is a
static layout problem, with no collision-free motion requirement.

The general question remains unresolved in this continuation. The immediate
goal is either a proved convex-faced obstruction or positive theorems that
eliminate plausible obstruction families.

## Established starting point

- The published simplicial theorem covers every triangulated surface when
  its triangles are the original faces: [Demaine et al. (2002)](https://erikdemaine.org/papers/VertexUnfolding_SoCG2002/).
- Endo and Suzuki prove that every *tight* polyhedron vertex-unfolds: no two
  nontriangular faces share a vertex. The final arXiv version removes the
  parallelogram restriction appearing in some earlier abstracts:
  [arXiv:1109.0001v3, Theorem 1.2](https://arxiv.org/pdf/1109.0001).
- The repository's [two-exception theorem](lower-bounds.md) covers at most
  two nontriangular faces, even when those faces are concave or incident.
- The existing [count-minimum proof](count-minima.md) covers every eligible
  surface with at most nine vertices. Its unrestricted obstruction with
  counts `(10,15,7)` uses concave faces and does not answer the present question.

Thus a convex-faced obstruction must have at least three nontriangular faces,
including an incident pair, and must satisfy `V >= 10`, `E >= 15`, `F >= 7`.
These are inherited lower bounds, not new claims of this continuation.

## The edge obstruction vertex-unfolds explicitly

The entire `(7,13,8)` edge-obstruction family has a particularly simple
[eight-face vertex unfolding](convex-faced-edge-family.md). Its face order is

\[
PQAB\;\mathbin{-}_{P}\;PBC
\;\mathbin{-}_{B}\;RSB
\;\mathbin{-}_{R}\;RAB
\;\mathbin{-}_{A}\;QAC
\;\mathbin{-}_{Q}\;PQC
\;\mathbin{-}_{C}\;SBC
\;\mathbin{-}_{S}\;RSCA.
\]

The two quadrilaterals occupy opposite terminal half-planes; the six
triangles occupy consecutive supporting strips. All seven hinge labels
are distinct. The proof covers every eligible convex-faced realization of
this incidence, so changing its coordinates cannot create a vertex obstruction.

## Why a different obstruction is needed

Two convex polygons can always meet at specified vertices without interior
overlap: put supporting lines through those vertices on one line, with the
polygons in opposite closed half-planes. Consequently the earlier concave-face
argument, which forbids every cross-color pairwise hinge, cannot carry over.
A convex-faced obstruction would need simultaneous constraints among several
faces or a global obstruction to connecting the layout.

A failed strip path is not a proof of ununfoldability. Strip constructions
are sufficient certificates only; vertex unfoldings may branch and may retain
whole original edges.

## Current work

The continuation is testing all seven-face convex-faced incidences and
developing unrestricted family theorems, including polygonal prisms and
small clusters of nontriangular faces. Discovery computations are used to
find short certificates; the intended deliverables are explicit mathematical
proofs that can be read without running those computations.

No priority claim is made for elementary support lemmas or for consequences
of the cited published theorems. Literature scope, especially intact original
faces versus grid subdivisions, is checked separately.
