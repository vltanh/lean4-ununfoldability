# What the small angle budgets rule out

This result excludes a specific local obstruction mechanism on the **44 cell
types with at most seven vertices** in the existing census. It does **not** prove
that these surfaces admit edge unfoldings: more detailed local sector constraints
and overlaps between distant faces remain possible.

The later [seven-vertex obstruction](convex-faced-seven-vertices.md) does
use more detailed local constraints and shows why this restricted statement
cannot be strengthened to all local patterns at seven vertices. The separate
[sharp local minimum theorem](local-overlap-minima.md) treats **every**
connected-sector angle condition in the smaller range `V ≤ 6` or `F ≤ 7`.

The mechanism combines two necessary conditions on a cut tree:

1. A negative-curvature vertex must have cut degree at least two.
2. At a degree-four vertex where every three consecutive face angles sum to more
   than $2\pi$, the cuts must include an opposite pair of incident edges.

The second assertion follows because two adjacent cuts leave one sector with
three faces. Three or four cuts already include an opposite pair. The first
assertion follows because zero or one cut leaves all incident angles in one
sector. A sector of angle greater than $2\pi$ cannot be developed without local
interior overlap.

These are the kinds of necessary cuts used in the local-overlap constructions
of [Lubiw and Lucier](https://cs.uwaterloo.ca/~alubiw/papers/localunf.pdf).
We test their simultaneous force here, without assuming that satisfying these
two tests is sufficient for an unfolding.

## A general inequality removes almost every pattern

Normalize all angles by $\pi$. Let $N$ be a set of negative-curvature vertices,
and let $S\subseteq N$ consist of degree-four vertices satisfying the second
condition. Write $a_v$ for the total normalized angle at vertex $v$.

For $v\in N\setminus S$, we have $a_v>2$. At $v\in S$, let its four corner
angles be $x_1,x_2,x_3,x_4$. Adding the four strict inequalities obtained by
omitting one corner gives

$$3(x_1+x_2+x_3+x_4)>8,$$

so $a_v>8/3$. Every other vertex has positive total angle.

For a spherical polygonal cellulation, summing the polygon angle formulas and
using Euler's identity gives

$$
\sum_v a_v=\sum_f (|f|-2)=2E-2F=2(V-2).
$$

Consequently every realizable pattern obeys

$$
2|N|+\frac23|S|<2(V-2),\qquad
\boxed{3|N|+|S|<3(V-2).}
$$

This remains valid when some convex face corners are flat. Only the selected
negative-curvature and three-corner inequalities are strict.

For example, three strong degree-four vertices on a six-vertex polyhedron are
impossible: their total angle alone would exceed $8\pi$, which is the entire
angle budget. Thus a proposed cut-cycle contradiction based on that particular
pattern cannot be realized geometrically.

The source draft
[`AngleBudget.lean`](../../../Ununfoldability/Edge/ConvexFaced/AngleBudget.lean)
proves the real weighted-sum inequality and the natural-number count corollary
under explicit positivity, angle-bound, and total-angle hypotheses. It does not
assume or assert a geometric minimum theorem. **It has not been compiled or
elaborated.**

## Exact finite result

For each of the 44 cell maps, the checker enumerates every primal spanning tree
and every pair of sets $S\subseteq N$, where $S$ contains only degree-four
vertices. It determines whether some tree meets both cut requirements.

| Item | Count |
| --- | ---: |
| Cell maps, $4\le V\le7$ | 44 |
| Primal spanning trees across these maps | 27,557 |
| Patterns $(S,N)$ | 15,601 |
| Patterns with no tree satisfying the requirements | 3,434 |
| Such patterns excluded by the general angle budget | 3,395 |
| Remaining patterns, excluded by exact rational inequalities | 39 |

All 39 remaining patterns have seven vertices. They consist of 5 patterns with
$(|S|,|N|)=(3,3)$, 24 with $(2,4)$, and 10 with $(1,4)$.

**Result.** For every convex polygonal angle assignment on each of these 44 cell
maps, there exists a spanning tree meeting the negative-vertex degree conditions
and the strong degree-four opposite-pair conditions simultaneously. Therefore
these two conditions alone cannot prove edge-ununfoldability on any of these
maps.

Completeness for the stated finite result is established by enumeration of all
trees and all patterns, not by trusting the 39 supplied rows. The maps are read
from the existing original-cell census, whose SHA-256 is

```text
60d8b0b770c8f3c8e453dd95832f0ba5daf17fa70bd1a00775bb646f6627b43a
```

The artifact also includes the exact faces and edges of all 44 maps. The checker
compares them with the census, verifies their edge sets and Euler counts, derives
the cyclic degree-four adjacencies from their face boundaries, enumerates the
trees, and checks every pattern. The independent census-completeness proof
remains part of the existing uncompiled source development.

## Meaning of the 39 rational certificates

For each remaining pattern, introduce one normalized variable $x_c$ per face
corner and one common strictness margin $\delta$. The constraints are

$$
\delta\le x_c\le1,\qquad
\sum_{c\in f}x_c=|f|-2,
$$

$$
\sum_{c\ni v}x_c\ge2+\delta\quad(v\in N),\qquad
\sum_{c\in Q}x_c\ge2+\delta
\quad(v\in S,\ Q\text{ a three-corner sector at }v).
$$

Any actual angle assignment satisfying the strict hypotheses supplies a positive
$\delta$, because there are finitely many positive corner angles and strict
sector excesses. The upper bound $x_c\le1$ permits flat corners.

Write the inequalities as $A x\le b$ and the equalities as $B x=d$, where the
last coordinate of $x$ is $\delta$. Each certificate supplies exact rational
multipliers $\mu\le0$ and unrestricted rational multipliers $\nu$ satisfying

$$
A^T\mu+B^T\nu=(0,\ldots,0,-1),\qquad b^T\mu+d^T\nu\ge0.
$$

Multiplying the inequalities reverses their directions because $\mu\le0$.
Adding the resulting inequalities and equalities gives

$$-\delta\ge b^T\mu+d^T\nu\ge0,$$

contradicting $\delta>0$. The verifier checks both displayed identities using
integer and rational arithmetic only. Floating-point optimization was used to
discover the multipliers; it is not used by the verifier and is not a premise
of the exclusion.

## Replay

From the repository root:

```bash
python scripts/edge/convex_faced_local_obstruction.py
```

The certificate is
[`convex_faced_local_obstruction.json.gz`](../../../data/edge/convex_faced_local_obstruction.json.gz).
The verifier uses only the Python standard library. Running it does not invoke
Lean, Lake, a compiler, an LP solver, or external enumeration software.

This is a computer-assisted exclusion of the specified obstruction mechanism.
It leaves the full convex-faced minimum problem open.
