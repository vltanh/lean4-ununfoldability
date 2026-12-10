# Complete support models for convex cyclic face lists

This note justifies the geometric completeness of the support-graph domains used in the [eight-face finite certificate](convex-faced-eight-faces.md). The argument is elementary. It does not claim that every combinatorial model is geometrically realizable, nor does it establish any whole-surface unfolding without the separate finite certificates.

## Theorem

Let `p0,...,p(n−1)` be the cyclic boundary list of a positive-area convex polygon, with `n≥3`. Flat marked points and consecutive repeated copies of a point are allowed. There is a simple graph `A` on these **labels** such that:

1. `A` has exactly `n` edges and every label is incident to an edge.
2. Whenever two edges have four different labels, their endpoints alternate in cyclic order.
3. Every edge `ij` is a positive-width weak support pair of the original polygon. In particular, `pi≠pj`, even though some other labels may coincide geometrically.

Consequently, all spanning `n`-edge cyclic thrackles form a complete sufficient model domain. Here “cyclic thrackle” means precisely condition 2; no realizability assertion is required. In fact the model supplied by this proof is connected.

## 1. The generic strictly convex case

Assume first that all `n` vertices are distinct extreme points and no two polygon edges are parallel. For a direction `u`, call `{i,j}` a strict support pair when `pi,pj` are the unique minimizing and maximizing vertices of `u·x`.

Regard directions modulo sign, as the projective circle of circumference `π`. Each polygon edge contributes its normal direction modulo `π`. The no-parallel-edges assumption makes these `n` event directions distinct. Away from the events, both extreme vertices are unique and constant within each of the `n` complementary open intervals.

Every event changes the unordered extreme pair. At the normal of an edge `pi p(i+1)`, one supporting vertex changes between its two endpoints. The opposite support is a unique vertex because another nonsingleton support face would be a parallel edge. This opposite vertex is distinct from both edge endpoints because the polygon has positive area. Thus the pairs immediately before and after the event differ, while sharing the unchanged opposite vertex.

No unordered strict pair occurs in two separate intervals of the projective circle. To see this, orient the pair so that `pi` is the minimum and `pj` the maximum. Its valid nonzero direction vectors satisfy finitely many strict homogeneous linear inequalities

\[
u\cdot(p_k-p_i)>0\quad(k\ne i),\qquad
u\cdot(p_j-p_k)>0\quad(k\ne j).
\]

They form an open convex cone contained in the open normal cone at `pj`, whose angular width is less than `π`. Its unit directions therefore form a single open arc, and its image modulo sign is connected. Reversing the order of the two endpoints gives the same projective arc. Since an event changes the pair, this arc can occupy only one complementary interval.

There are therefore exactly `n` distinct strict support pairs. Every vertex occurs in one, by choosing a generic direction in its nonempty open normal cone. Moreover, the pairs in cyclic event order share endpoints successively, so their graph is connected.

## 2. Disjoint strict pairs alternate

Suppose two strict pairs do not share an endpoint. If their endpoints do not alternate, relabel the four vertices in cyclic order as `a,b,c,d`, with pairs `ab` and `cd`. The other diagonals intersect internally:

\[
\lambda a+(1-\lambda)c=\mu b+(1-\mu)d,
\qquad 0<\lambda,\mu<1.
\]

Normalize a support functional for `ab` to values zero at `a` and one at `b`. Its values at `c,d` lie strictly between zero and one. Applying it to the displayed equality gives `μ<1−λ`.

Normalize a support functional for `cd` similarly. Its values at `a,b` lie strictly between zero and one. The same equality gives `1−μ<λ`, a contradiction. Thus disjoint strict pairs alternate. This proves all asserted combinatorial properties in the generic case.

## 3. Strictly convex generic approximations exist

We supply the approximation explicitly, to cover repeated labels without relying on an unstated perturbation claim.

Translate an interior point of the original hull `K` to the origin. Express its genuine hull sides as

\[
K=\{x:u_j\cdot x\le c_j,\ 1\le j\le m\},
\qquad c_j>0,
\]

where the `u_j` are unit outer normals. Put `c*=min c_j` and, for sufficiently small positive `t`, define

\[
f_t(x)=\sum_{j=1}^{m}\exp\left(\frac{u_j\cdot x-c_j}{t}\right),
\qquad K_t=\{x:f_t(x)\le1\},
\qquad\delta_t=\frac{t\log m}{c_*}.
\]

The normals span the plane, so the Hessian of `f_t` is positive definite. Thus `f_t` is strictly convex, and `K_t` is a strictly convex body. Direct substitution gives

\[
(1-\delta_t)K\subseteq K_t\subseteq K
\]

when `δt<1`. In particular `K_t` contains the origin in its interior and converges to `K`. Its radial boundary function is squeezed uniformly between `(1−δt)r_K` and `r_K`.

The radial angles of the original listed points occur in cyclic order. Equal angles correspond exactly to repeated copies of the same boundary point. Perturb these finitely many angles by arbitrarily small amounts to make them strictly increasing cyclically, while preserving their label order, and choose the corresponding boundary points of `K_t`. Continuity of the radial function and the displayed sandwich show that these points converge, label by label, to the original list.

Distinct points on the boundary of a strictly convex body are in strictly convex position. They therefore give a strictly convex `n`-gon in the prescribed label order, even when the limiting list contains flat points or duplicates.

Finally perturb these vertices by an arbitrarily smaller amount to eliminate parallel edges. Strict convexity in a fixed cyclic order is an open condition. The finitely many equations

\[
\det(q_{i+1}-q_i,\ q_{j+1}-q_j)=0\qquad(i\ne j)
\]

are proper polynomial conditions in the vertex coordinates, so their union has empty interior. A perturbation avoiding all of them exists inside the open set of strictly convex configurations. This yields a sequence of generic strictly convex labeled polygons converging to the original list.

## 4. Passage to the limit preserves positive width

For each approximating polygon take its strict support graph from Sections 1–2. There are finitely many graphs on `n` labels, so a subsequence has the same graph `A` throughout. This graph has `n` edges, spans the labels, is connected, and has the cyclic alternation property.

For each edge `ij`, orient a unit support normal with `qi` minimizing and `qj` maximizing. Compactness of the unit circle, applied to the finitely many edges simultaneously, supplies a further subsequence on which all these normals converge to unit vectors. The support inequalities pass to the limit. Thus the limiting functional attains its minimum at `pi` and maximum at `pj` over all listed points, hence over their convex hull `K`.

The limiting vector is unit, not zero. Because `K` has positive area, it contains some disk of radius `r>0`; its width in every unit direction is at least `2r`. Therefore the limiting width is positive. No edge of `A` can connect two labels that collapse to the same point. This is the required positive-width assertion, and completes the theorem.

## 5. Finite model-domain audit

For `n=3,4,5,6,7`, independent exhaustive enumeration of all `n`-element subsets of the complete graph's edge set, retaining only spanning sets with cyclic alternation for every disjoint pair, gives:

| Number of labels | Models |
|---:|---:|
| 3 | 1 |
| 4 | 4 |
| 5 | 11 |
| 6 | 26 |
| 7 | 57 |

The exact test for edges `a<b` and `c<d` with four distinct endpoints is `(a<c<b) XOR (a<d<b)`. At seven labels the exhaustive outer domain has only `choose(21,7)=116280` subsets. The counts above were independently reproduced during this audit.

These finite counts corroborate the complete domains. The proof of geometric completeness is Sections 1–4 and does not depend on the counts. The [eight-face certificate](convex-faced-eight-faces.md) supplies the separate exhaustive coverage of these models on every required cubic incidence, using only model edges or valid terminal ports.
