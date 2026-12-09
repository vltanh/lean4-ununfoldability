# Vertex unfolding: every polygonal pyramid unfolds

**The counterexamples in this repository are edge-ununfoldable but vertex-unfoldable.** In fact, every embedded pyramid over a simple polygonal base has a vertex unfolding that keeps the entire base as one face. This includes every member of the family, without adding the diagonal `AC`.

![A vertex unfolding of the five original faces, with successive triangles in disjoint vertical strips.](../diagrams/vertex_unfolding.png)

## The distinction

An edge unfolding keeps the faces connected through retained edges. A vertex unfolding permits faces to remain connected only at common vertices, so its planar image can be connected while its interior is disconnected. This is the definition in Demaine, Eppstein, Erickson, Hart, and O'Rourke, *Vertex-Unfoldings of Simplicial Manifolds* (SoCG 2002), Section 1. Their Lemma 2 gives the triangle-strip construction used below. [Primary paper](https://erikdemaine.org/papers/VertexUnfolding_SoCG2002/paper.pdf).

Cutting separates copies of original vertices. A retained vertex connection identifies only the selected incident faces; other copies of the same original vertex can occur elsewhere in the layout. No cut through the interior of a face is needed here.

## Triangle-strip lemma

**Lemma.** Given a nondegenerate triangle and any two distinct vertices designated as entry and exit, there is an isometric planar placement in a vertical strip in which the entry is the unique leftmost point, the exit is the unique rightmost point, and the third vertex lies strictly between their vertical supporting lines.

One geometric construction takes the horizontal projection perpendicular to the median from the third vertex to the midpoint of the entry-exit edge. The third vertex then has the average horizontal coordinate of the two endpoints. Nondegeneracy prevents the two endpoint projections from coinciding. Choose the sign of the projection so the exit is on the right.

The following formulas make the construction explicit. Let `X,Y,Z` be the spatial entry, exit, and third vertices. Set

\[
d=Y-X,\qquad m=Z-\frac{X+Y}{2},\qquad
a=\|m\|,\qquad
w=\frac{\|d\times m\|}{a},\qquad
q=-\frac{d\cdot m}{a}.
\]

The triangle is nondegenerate, so `a>0` and `w>0`. Place

\[
X'=(0,0),\qquad Y'=(w,q),\qquad
Z'=\left(\frac w2,\frac q2-a\right).
\]

Lagrange's identity gives

\[
w^2+q^2=\|d\|^2.
\]

The other two squared side lengths are

\[
\begin{aligned}
\|Z'-X'\|^2
 &=\frac{\|d\|^2}{4}-qa+a^2
 =\left\|m+\frac d2\right\|^2=\|Z-X\|^2,\\
\|Z'-Y'\|^2
 &=\frac{\|d\|^2}{4}+qa+a^2
 =\left\|m-\frac d2\right\|^2=\|Z-Y\|^2.
\end{aligned}
\]

Thus the placement is an isometry. The horizontal coordinates are `0,w,w/2`. By convexity, the triangle lies in `0≤x≤w`, meeting the left boundary only at `X'` and the right boundary only at `Y'`. The formula has `det(Y'-X', Z'-X')=-wa<0`; it therefore gives a consistent orientation for the side faces when the base boundary is oriented counterclockwise. Reflecting all vertical coordinates gives the other orientation if desired.

## Theorem: every pyramid has a vertex unfolding

Let a simple planar polygon have boundary vertices

\[
v_0,v_1,\ldots,v_{k-1},
\]

and let `P` lie off its plane. Its pyramid has the intact polygonal face `Q` and the triangular faces

\[
T_i=P v_i v_{i+1},\qquad 0\le i<k,
\]

with indices modulo `k`.

Choose a direction whose supporting line meets `Q` at a unique hull vertex. Relabel that vertex `v_0`, move it to the origin, and rotate the base so all of `Q` lies in `x≤0`, with `Q∩{x=0}={v_0}`.

Starting at `u_0=(0,0)`, apply the strip lemma to each `T_i`, using `v_i` as its entry and `v_{i+1}` as its exit. Translate its entry to `u_i`, and let its exit be `u_{i+1}`. In terms of the formulas above,

\[
u_{i+1}=u_i+(w_i,q_i).
\]

Every `w_i` is positive. Therefore the side triangles occupy successive strips with disjoint interiors. Consecutive triangles meet only at their common entry-exit vertex; nonconsecutive triangles are disjoint. The first triangle meets `Q` only at `v_0`, and all later triangles lie strictly to its right. The resulting layout is connected and has no overlapping face interiors or unintended boundary contacts.

The retained connections are

\[
Q\;\mathbin{-}_{v_0}\;T_0\;\mathbin{-}_{v_1}\;T_1
\;\mathbin{-}_{v_2}\;\cdots
\;\mathbin{-}_{v_{k-1}}\;T_{k-1}.
\]

The exit of the last triangle is a separate copy of `v_0`; it is not reattached to the base. The apex also has a separate copy in each side triangle. All connections identify original incident vertices, all faces remain intact, and the selected contacts are noncrossing in the original vertex neighborhoods. This proves the theorem.

This theorem is a direct application of the standard strip lemma, rather than a new claim about arbitrary polygonal polyhedra.

## Application to this family

For every real `n≥1`, use

\[
A=(0,0,0),\quad B=(35n,0,0),\quad C=(29n,1,0),\quad
D=(100n,7,0),\quad P=(37n,1,3).
\]

Rotate the base by 180 degrees in its plane, so `A=(0,0)` is its unique rightmost vertex. The construction gives the vertex chain

\[
Q\;\mathbin{-}_{A}\;PAB
\;\mathbin{-}_{B}\;PBC
\;\mathbin{-}_{C}\;PCD
\;\mathbin{-}_{D}\;PDA.
\]

The last face has a separate copy of `A`. **The quadrilateral `ABCD` is never subdivided.** Thus the same family separates two properties:

| Unfolding requirement | Result for every `n≥1` |
| --- | --- |
| One piece connected through retained edges | Impossible, by the counterexample theorem |
| One piece allowed to connect only at vertices | Explicitly possible, by the construction above |

The accompanying [drawing program](../diagrams/vertex_unfolding.py) implements the displayed formulas. Its default illustration uses `n=1`; `--n` selects any other family member. The proof is the strip separation argument, not a floating-point intersection test.

## Context and limits

Demaine et al. prove that every connected triangulated 2-manifold admits a vertex unfolding (Theorem 1 of the 2002 paper). That general theorem alone would not justify keeping this nonconvex quadrilateral intact; the pyramid construction above does.

Vertex-ununfoldable polyhedra nevertheless exist when nontriangular faces are permitted. Abel, Demaine, and Demaine construct a topologically convex example in *A Topologically Convex Vertex-Ununfoldable Polyhedron* (CCCG 2011). [Primary paper page](https://erikdemaine.org/papers/VertexUnunfoldable_CCCG2011/). The five-face example here does not establish any minimum for vertex-ununfoldability.

The separate [twelve-vertex, eight-face construction](VERTEX_COUNTEREXAMPLE.md)
now gives a smaller vertex-ununfoldable example with a pen-and-paper proof.
The positive [two-exceptional-face theorem](VERTEX_LOWER_BOUNDS.md) and
[small-polyhedron theorem](VERTEX_SMALL_CASES.md) give the accompanying
lower bounds. These results have no Lean formalization.

This document supplies a mathematical construction and a reproducible illustration. It is not a Lean formalization or a claim that a collision-free continuous unfolding motion has been established.
