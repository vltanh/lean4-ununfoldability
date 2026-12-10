# An explicit vertex unfolding of the seven-vertex edge obstruction

## Result and scope

Every eligible convex-faced realization of the eight-face incidence

\[
\begin{array}{c|c@{\qquad}c|c}
0&PQAB&1&RSCA\\
2&RSB&3&RAB\\
4&SBC&5&PBC\\
6&PQC&7&QAC
\end{array}
\]

has an original-face vertex unfolding. In particular, this applies to both
the integer-coordinate edge-ununfoldable example and every member of its
real family \(t\ge32\).

This positivity already follows abstractly from the repository's
[two-nontriangular-face theorem](lower-bounds.md).
The contribution here is a short, explicit face chain which requires only
the elementary triangle-strip lemma; it does not require the triangulated-disk
theorem or any search certificate. No novelty claim is made for the general
strip method.

## 1. The chain

Retain precisely the following original vertex connections:

\[
PQAB\;\mathbin{-}_{P}\;PBC
\;\mathbin{-}_{B}\;RSB
\;\mathbin{-}_{R}\;RAB
\;\mathbin{-}_{A}\;QAC
\;\mathbin{-}_{Q}\;PQC
\;\mathbin{-}_{C}\;SBC
\;\mathbin{-}_{S}\;RSCA.
\]

In the existing face numbering the order is

\[
\boxed{0,5,2,3,7,6,4,1}.
\]

The six internal faces are triangles. Their entry and exit vertices are:

| Face | Entry | Exit | Third vertex |
| --- | --- | --- | --- |
| \(PBC\) | \(P\) | \(B\) | \(C\) |
| \(RSB\) | \(B\) | \(R\) | \(S\) |
| \(RAB\) | \(R\) | \(A\) | \(B\) |
| \(QAC\) | \(A\) | \(Q\) | \(C\) |
| \(PQC\) | \(Q\) | \(C\) | \(P\) |
| \(SBC\) | \(C\) | \(S\) | \(B\) |

All seven retained hinge labels \(P,B,R,A,Q,C,S\) are distinct. Thus no
original vertex carries two separate retained connections which could
interleave in its cyclic link. Other occurrences of a label become separate
copies of that original vertex.

## 2. Triangle strips

For completeness, let \(X,Y,Z\) be a nondegenerate triangle with entry
\(X\), exit \(Y\), and third vertex \(Z\). Put

\[
d=Y-X,\qquad m=Z-\frac{X+Y}{2},\qquad
a=\|m\|,\qquad
w=\frac{\|d\times m\|}{a},\qquad
q=-\frac{d\cdot m}{a}.
\]

Nondegeneracy implies \(a,w>0\). The planar points

\[
X'=(0,0),\qquad Y'=(w,q),\qquad
Z'=\left(\frac w2,\frac q2-a\right)
\]

have exactly the original three side lengths. Indeed,

\[
w^2+q^2=\|d\|^2,
\]

and the other two squared lengths are

\[
\frac{\|d\|^2}{4}-qa+a^2=\|m+d/2\|^2,
\qquad
\frac{\|d\|^2}{4}+qa+a^2=\|m-d/2\|^2.
\]

The triangle lies in \(0\le x\le w\), meeting the two supporting lines
only at its entry and exit respectively. Reflecting the vertical coordinate
gives the other orientation, so the required orientation of each source
face can be respected. This is the standard strip lemma used in
[Demaine et al., SoCG 2002, Lemma 2](https://erikdemaine.org/papers/VertexUnfolding_SoCG2002/paper.pdf).

Starting at \(u_0=(0,0)\), apply the formula to the six rows in the table,
translate the entry of row \(i\) to \(u_i\), and put

\[
u_{i+1}=u_i+(w_i,q_i).
\]

Use the corresponding sign of \(q_i\) if that row's vertical coordinate
was reflected. All widths are positive. The six triangular interiors
therefore lie in disjoint successive open vertical strips. Consecutive
triangles meet only at the designated hinge, and nonconsecutive triangles
are disjoint.

## 3. Keep both quadrilaterals intact

Place the convex quadrilateral \(PQAB\) in \(x\le0\), with its vertex
\(P\) at \(u_0\), by rotating a supporting line at \(P\) to the vertical.
Let \(W=\sum_{i=0}^{5}w_i\). Place \(RSCA\) in \(x\ge W\), with
\(S\) at \(u_6\), in the same manner.

Each endpoint quadrilateral meets the triangular chain only at its intended
hinge: the neighboring triangle has a unique point on the common supporting
line. This remains true if a quadrilateral has a flat corner and its
supporting line contains a whole edge. The two endpoint quadrilaterals
cannot meet each other because \(W>0\).

Every face is now an isometric copy of the original intact polygon. The
layout is connected by the seven displayed original vertex hinges and has
pairwise disjoint face interiors. The hinges respect the noncrossing cyclic
order, since each original vertex is used for at most one connection.
No original edge is needed as a retained hinge and no polygon is subdivided.
This proves the result.

## 4. Consequences for the edge-obstruction family

For every \(t\ge32\), substitute

\[
\begin{aligned}
A&=(0,0,0),&B&=(1,0,0),&C&=(1,1,0),\\
P&=(t+1,1,-1),&Q&=(1-t,1,-1),\\
R&=(1-t,-t,1),&S&=(t+1,t,1)
\end{aligned}
\]

into the six triangle formulas. The existing edge-family proof establishes
embeddedness, nondegenerate triangular faces, and strict convexity of both
quadrilaterals for this parameter range, so every hypothesis above holds.
There is no parameter-dependent case split in the vertex construction.

Thus this entire family separates edge unfolding from vertex unfolding:
the former is impossible, while the latter has the displayed explicit
eight-face chain. Changing only the coordinates while retaining this
convex-faced incidence cannot produce a vertex-ununfoldable counterexample.

This proves existence of a static planar layout. It does not assert a
collision-free continuous unfolding motion.
