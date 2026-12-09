# Every twice-truncated tetrahedron admits a vertex unfolding

This is a self-contained finite strip certificate for the last six-face
combinatorial type. The argument applies to embedded topologically convex
polyhedra with simple planar faces, including concave faces and flat corners.
Every original face remains intact. No numerical geometry or exhaustive-search
assertion is a premise of the proof.

## 1. Statement and strip construction

**Theorem.** Every such realization of the face complex

\[
\begin{array}{lll}
P=(a,b,e,x,c),&Q=(a,b,f,y,d),&R=(c,x,y,d),\\
S=(e,x,y,f),&T=(a,c,d),&U=(b,e,f)
\end{array}
\]

has a nonoverlapping vertex unfolding. This is the combinatorial tetrahedron
with two vertices truncated: it has eight vertices, twelve edges, and six faces.

Call a pair of vertices of a planar polygon **admissible** if some linear
functional has them as its unique minimum and maximum on the polygon. Call a
single vertex **exposed** if it is a vertex of the polygon's convex hull.

A face path such as

\[
P-a-T-d-R-x-S-f-U-b-Q
\]

means that consecutive faces remain joined at the intervening original vertex.
If the two listed vertices of each internal face are admissible, and the one
listed vertex of each endpoint face is exposed, the path gives an unfolding:
place each internal face in its own vertical strip, with its incoming hinge on
the left supporting line and its outgoing hinge on the right supporting line.
Translate consecutive faces to identify their selected hinges. Put the two
endpoint faces in the outer half-planes. Unique support points ensure that
successive faces meet only at their hinges; all other faces have disjoint
interiors and disjoint strips. All paths below use six distinct faces and five
distinct hinge vertices, so the retained connections do not cross in an original
vertex neighborhood. Thus it suffices to exhibit an admissible face path.

## 2. Fifteen sufficient models for a pentagon

Any two vertices of a nondegenerate triangle can be its unique minimum and
maximum under a suitable linear functional. In a convex quadrilateral, both
opposite pairs are admissible: projection perpendicular to one diagonal puts
its endpoints at the same intermediate value and the endpoints of the other
diagonal strictly on either side.

We also need the following elementary fact.

**Lemma.** Every strictly convex pentagon has four vertices whose two diagonal
pairs are admissible for the whole pentagon.

**Proof.** Form a graph on its five vertices, joining each pair that can be the
unique minimum and maximum of a linear functional. Every vertex has an incident
edge: choose a generic functional in its open normal cone. The graph has no
vertex incident to every edge. Indeed, for any specified vertex, choose a
functional taking opposite signs on its two incident edge vectors, then perturb
generically. That vertex is neither its minimum nor its maximum.

A graph with no two disjoint edges is a star or a triangle together with isolated
vertices: starting with edges sharing a vertex, an edge avoiding their common
vertex must join their other endpoints, after which no edge can leave that
triangle. Since our graph has five nonisolated vertices and no common center,
it therefore has two disjoint edges.

These two admissible chords must cross. Otherwise label their endpoints in
cyclic order as \(a,b,c,d\), with the two pairs \(ab\) and \(cd\). The diagonals
of this convex quadrilateral meet, so

\[
\lambda a+(1-\lambda)c=\mu b+(1-\mu)d,
\qquad 0<\lambda,\mu<1.
\]

A functional with unique minimum \(a\), normalized to value zero, and unique
maximum \(b\), normalized to value one, puts \(c,d\) strictly between zero and
one. Applying it to the displayed equation gives
\(\mu<1-\lambda\). A functional with unique minimum \(c\) and maximum \(d\)
gives \(1-\mu<\lambda\), a contradiction. The two disjoint admissible chords
are consequently the diagonals of their four endpoints. ∎

For a pentagon with cyclic vertices \(v_0,v_1,v_2,v_3,v_4\), choose a model as
follows.

- If its actual convex hull is a triangle, select the model naming exactly
  those three hull vertices. Every pair among them is admissible.
- If its actual convex hull is a quadrilateral, use its four hull vertices and
  their two diagonal pairs.
- If its actual convex hull is a pentagon, use four vertices and the two
  diagonal pairs supplied by the lemma.

In the last two cases the model intentionally uses only two pairs and four
exposed vertices; other available choices can be discarded. **A triangular
model is used only when the actual hull is a triangle.** An omitted vertex in
a four-vertex model need not be geometrically nonexposed.

The fifteen models are numbered in the following table. In rows 0–9 every
pair among the three listed vertices is permitted. In rows 10–14 only the two
diagonals of the listed four-vertex cycle are permitted. A vertex appearing
in a model is permitted as an endpoint hinge.

| Type | Model for \(P=(a,b,e,x,c)\) | Model for \(Q=(a,b,f,y,d)\) |
| --- | --- | --- |
| 0 | \(a,b,e\) | \(a,b,f\) |
| 1 | \(a,b,x\) | \(a,b,y\) |
| 2 | \(a,b,c\) | \(a,b,d\) |
| 3 | \(a,e,x\) | \(a,f,y\) |
| 4 | \(a,e,c\) | \(a,f,d\) |
| 5 | \(a,x,c\) | \(a,y,d\) |
| 6 | \(b,e,x\) | \(b,f,y\) |
| 7 | \(b,e,c\) | \(b,f,d\) |
| 8 | \(b,x,c\) | \(b,y,d\) |
| 9 | \(e,x,c\) | \(f,y,d\) |
| 10 | \(b,e,x,c\) | \(b,f,y,d\) |
| 11 | \(a,e,x,c\) | \(a,f,y,d\) |
| 12 | \(a,b,x,c\) | \(a,b,y,d\) |
| 13 | \(a,b,e,c\) | \(a,b,f,d\) |
| 14 | \(a,b,e,x\) | \(a,b,f,y\) |

The quadrilateral models are numbered 0–4. Model 0 means a strictly convex
quadrilateral and permits its two opposite pairs and all four endpoints.
Models 1–4 mean an actual triangular hull, omitting respectively the first,
second, third, or fourth corner in the displayed face cycle; every pair among
the other three vertices and each of those endpoints is permitted. Thus the
omitted vertices for \(R\) are \(c,x,y,d\), and those for \(S\) are
\(e,x,y,f\), in that order. This includes a flat omitted corner.

Write \((p,q,r,s)\) for the selected models of \(P,Q,R,S\). Triangles \(T,U\)
need no model: all their distinct pairs and all their endpoints are available.

## 3. Nine cases for the quadrilateral models

Two symmetries of the face complex suffice:

\[
\sigma=(c\ d)(e\ f)(x\ y),\qquad
\tau=(a\ b)(c\ e)(d\ f).
\]

The first interchanges \(P,Q\) and replaces both quadrilateral model indices
by \(\rho=(0,4,3,2,1)\). The second interchanges \(R,S\), and also \(T,U\),
while preserving the model index in each quadrilateral. They commute. Relabel
by one of these four symmetries, then read the pentagon model numbers in the
fixed cycles again. This reduces \((r,s)\) to one of the nine representatives
in the first column below. The other columns list its complete orbit, so the
reduction can be checked directly.

| Representative \((r,s)\) | Complete orbit |
| --- | --- |
| \((0,0)\) | \((0,0)\) |
| \((0,1)\) | \((0,1),(0,4),(1,0),(4,0)\) |
| \((0,2)\) | \((0,2),(0,3),(2,0),(3,0)\) |
| \((1,1)\) | \((1,1),(4,4)\) |
| \((1,2)\) | \((1,2),(4,3),(2,1),(3,4)\) |
| \((1,3)\) | \((1,3),(4,2),(3,1),(2,4)\) |
| \((1,4)\) | \((1,4),(4,1)\) |
| \((2,2)\) | \((2,2),(3,3)\) |
| \((2,3)\) | \((2,3),(3,2)\) |

## 4. Explicit paths and their allowable models

The next two tables make the finite certificate fully explicit. The letters
\(A,\ldots,N\) abbreviate sets of pentagon model indices. For each set we also
show the required pair, or single endpoint, that generates it. Consequently
every set can be checked directly against the fifteen-model table, without
any geometric or computational inference.

| Set | Requirement in \(P\) | Requirement in \(Q\) | Permitted model indices |
| --- | --- | --- | --- |
| \(A\) | \(ac\) | \(ad\) | \(\{2,4,5\}\) |
| \(B\) | \(be\) | \(bf\) | \(\{0,6,7\}\) |
| \(C\) | \(ex\) | \(fy\) | \(\{3,6,9\}\) |
| \(D\) | \(xc\) | \(yd\) | \(\{5,8,9\}\) |
| \(E\) | \(ec\) | \(fd\) | \(\{4,7,9,10,11\}\) |
| \(F\) | \(ax\) | \(ay\) | \(\{1,3,5,11,12\}\) |
| \(G\) | \(bc\) | \(bd\) | \(\{2,7,8,12,13\}\) |
| \(H\) | \(c\) (endpoint) | \(d\) (endpoint) | \(\{2,4,5,7,8,9,10,11,12,13\}\) |
| \(I\) | \(bx\) | \(by\) | \(\{1,6,8,10,14\}\) |
| \(J\) | \(x\) (endpoint) | \(y\) (endpoint) | \(\{1,3,5,6,8,9,10,11,12,14\}\) |
| \(K\) | \(ae\) | \(af\) | \(\{0,3,4,13,14\}\) |
| \(L\) | \(e\) (endpoint) | \(f\) (endpoint) | \(\{0,3,4,6,7,9,10,11,13,14\}\) |
| \(M\) | \(b\) (endpoint) | \(b\) (endpoint) | \(\{0,1,2,6,7,8,10,12,13,14\}\) |
| \(N\) | \(a\) (endpoint) | \(a\) (endpoint) | \(\{0,1,2,3,4,5,11,12,13,14\}\) |

Each path below is read alternately as face, hinge, face, hinge, and so on.
Its two pentagon columns name the corresponding sets above; its two
quadrilateral columns give the allowable model indices directly. These are
sufficient conditions for that path to work. The six faces occur once each,
and all five hinges in each row are distinct.

| No. | Face path with its hinges | \(P\) | \(Q\) | \(R\) | \(S\) |
| --- | --- | --- | --- | --- | --- |
| 1 | \(P-a-T-d-R-x-S-f-U-b-Q\) | \(N\) | \(M\) | \(\{0,1,3\}\) | \(\{0,1,3\}\) |
| 2 | \(P-a-T-d-R-y-S-e-U-b-Q\) | \(N\) | \(M\) | \(\{1,2\}\) | \(\{0,2,4\}\) |
| 3 | \(P-b-U-f-S-x-R-d-T-a-Q\) | \(M\) | \(N\) | \(\{0,1,3\}\) | \(\{0,1,3\}\) |
| 4 | \(P-e-U-f-S-y-R-c-T-d-Q\) | \(L\) | \(H\) | \(\{0,2,4\}\) | \(\{1,2\}\) |
| 5 | \(P-c-T-d-R-y-S-e-U-f-Q\) | \(H\) | \(L\) | \(\{1,2\}\) | \(\{0,2,4\}\) |
| 6 | \(Q-y-R-d-T-c-P-e-U-f-S\) | \(E\) | \(J\) | \(\{1,2\}\) | \(\{0,1,2,3\}\) |
| 7 | \(P-b-U-e-S-f-Q-a-T-d-R\) | \(M\) | \(K\) | \(\{0,1,2,3\}\) | \(\{2,3\}\) |
| 8 | \(P-x-R-d-T-a-Q-y-S-e-U\) | \(J\) | \(F\) | \(\{0,1,3\}\) | \(\{0,2,4\}\) |
| 9 | \(P-a-T-c-R-y-Q-b-U-e-S\) | \(N\) | \(I\) | \(\{0,2,4\}\) | \(\{0,2,3,4\}\) |
| 10 | \(Q-b-U-f-S-x-P-c-T-d-R\) | \(D\) | \(M\) | \(\{0,1,2,3\}\) | \(\{0,1,3\}\) |
| 11 | \(P-b-U-e-S-y-R-c-T-d-Q\) | \(M\) | \(H\) | \(\{0,2,4\}\) | \(\{0,2,4\}\) |
| 12 | \(Q-y-R-d-T-a-P-e-U-f-S\) | \(K\) | \(J\) | \(\{1,2\}\) | \(\{0,1,2,3\}\) |
| 13 | \(Q-f-U-e-S-x-P-a-T-d-R\) | \(F\) | \(L\) | \(\{0,1,2,3\}\) | \(\{3,4\}\) |
| 14 | \(P-b-U-e-S-y-R-d-T-a-Q\) | \(M\) | \(N\) | \(\{1,2\}\) | \(\{0,2,4\}\) |
| 15 | \(Q-f-S-x-R-d-T-c-P-e-U\) | \(E\) | \(L\) | \(\{0,1,3\}\) | \(\{0,1,3\}\) |
| 16 | \(P-e-S-f-U-b-Q-d-R-c-T\) | \(L\) | \(G\) | \(\{2,3\}\) | \(\{2,3\}\) |
| 17 | \(Q-y-S-f-U-b-P-x-R-d-T\) | \(I\) | \(J\) | \(\{0,1,3\}\) | \(\{1,2\}\) |
| 18 | \(P-a-T-c-R-y-S-e-U-f-Q\) | \(N\) | \(L\) | \(\{0,2,4\}\) | \(\{0,2,4\}\) |
| 19 | \(Q-y-R-d-T-c-P-b-U-e-S\) | \(G\) | \(J\) | \(\{1,2\}\) | \(\{0,2,3,4\}\) |
| 20 | \(P-x-S-e-U-b-Q-y-R-d-T\) | \(J\) | \(I\) | \(\{1,2\}\) | \(\{3,4\}\) |
| 21 | \(P-a-T-d-R-x-S-y-Q-f-U\) | \(N\) | \(C\) | \(\{0,1,3\}\) | \(\{1,4\}\) |
| 22 | \(Q-a-P-c-T-d-R-x-S-f-U\) | \(A\) | \(N\) | \(\{0,1,3\}\) | \(\{0,1,3\}\) |
| 23 | \(Q-b-U-f-S-e-P-c-T-d-R\) | \(E\) | \(M\) | \(\{0,1,2,3\}\) | \(\{2,3\}\) |
| 24 | \(S-y-R-x-P-e-U-f-Q-d-T\) | \(C\) | \(E\) | \(\{1,4\}\) | \(\{0,1,2,4\}\) |
| 25 | \(P-a-T-c-R-d-Q-b-U-e-S\) | \(N\) | \(G\) | \(\{2,3\}\) | \(\{0,2,3,4\}\) |
| 26 | \(P-x-S-e-U-f-Q-d-R-c-T\) | \(J\) | \(E\) | \(\{2,3\}\) | \(\{3,4\}\) |
| 27 | \(P-c-T-a-Q-d-R-y-S-e-U\) | \(H\) | \(A\) | \(\{1,2\}\) | \(\{0,2,4\}\) |
| 28 | \(P-b-Q-f-U-e-S-y-R-c-T\) | \(M\) | \(B\) | \(\{0,2,4\}\) | \(\{0,2,4\}\) |
| 29 | \(Q-d-R-c-T-a-P-x-S-e-U\) | \(F\) | \(H\) | \(\{2,3\}\) | \(\{3,4\}\) |
| 30 | \(Q-f-S-e-U-b-P-x-R-d-T\) | \(I\) | \(L\) | \(\{0,1,3\}\) | \(\{2,3\}\) |
| 31 | \(P-a-Q-d-T-c-R-y-S-e-U\) | \(N\) | \(A\) | \(\{0,2,4\}\) | \(\{0,2,4\}\) |
| 32 | \(P-c-R-d-T-a-Q-f-S-e-U\) | \(H\) | \(K\) | \(\{2,3\}\) | \(\{2,3\}\) |

For example, path 1 uses endpoints \(a\) of \(P\) and \(b\) of \(Q\), giving
sets \(N,M\). Its pair in \(R\) is \(dx\): that is an opposite pair in model 0,
and avoids the omitted corner in models 1 and 3. Its pair in \(S\) is \(xf\),
which has the same allowable indices. The triangles allow their listed pairs
without restriction. The remaining rows are read in exactly this fashion.

## 5. Decision table covering all models

For each normalized pair \((r,s)\) and each value of \(p\), the next tables
list three or four candidate path numbers. They have the following two
properties, each verifiable from the preceding path and set tables:

1. Every listed path permits that row's \(p\) and that column's \(r,s\).
2. The union of their \(Q\)-model sets is \(\{0,1,\ldots,14\}\).

The sole starred cell has union \(\{0,1,\ldots,14\}\setminus\{5\}\). Section 6
shows that its missing configuration is geometrically impossible. Thus the
certificate consists only of the displayed path incidences, model memberships,
and unions of explicitly listed finite sets.

For illustration, the first cell gives paths 1,3,11. Their \(Q\) sets are
\(M,N,H\), whose union is every model index. Their \(P\) sets \(N,M,M\) all
contain 0, and all three paths permit \(r=s=0\). This cell therefore handles
every possible \(q\) when \(p=r=s=0\).

| \(p\) | \((r,s)=(0,0)\) | \((r,s)=(0,1)\) | \((r,s)=(0,2)\) |
| --- | --- | --- | --- |
| 0 | 1, 3, 11 | 1, 3, 4 | 4, 7, 9 |
| 1 | 1, 3, 11 | 1, 3, 17 | 7, 9, 11 |
| 2 | 1, 3, 11 | 1, 3, 21 | 7, 9, 11 |
| 3 | 1, 8, 18 | 1, 4, 21 | 4, 8, 18 |
| 4 | 1, 15, 22 | 1, 4, 15 | 4, 9, 18 |
| 5 | 1, 8, 18 | 1, 21, 22 | 8, 9, 18, 31 |
| 6 | 3, 11, 28 | 3, 4, 17 | 4, 7, 17 |
| 7 | 3, 11, 15 | 3, 4, 15 | 4, 7, 23 |
| 8 | 3, 10, 11 | 3, 10, 17 | 7, 11, 17 |
| 9 | 8, 10, 15 | 4, 10, 15 | 4, 8, 23 |
| 10 | 3, 11, 15 | 3, 4, 15 | 4, 7, 17 |
| 11 | 1, 8, 15 | 1, 4, 15 | 4, 8, 18 |
| 12 | 1, 3, 11 | 1, 3, 21 | 7, 9, 11 |
| 13 | 1, 3, 11 | 1, 3, 4 | 4, 7, 9 |
| 14 | 1, 3, 11 | 1, 3, 4 | 4, 7, 9 |

| \(p\) | \((r,s)=(1,1)\) | \((r,s)=(1,2)\) | \((r,s)=(1,3)\) |
| --- | --- | --- | --- |
| 0 | 1, 3, 12 | 2, 7, 12 | 1, 3, 12 |
| 1 | 1, 3, 17 | 2, 7, 17 | 1, 3, 13 |
| 2 | 1, 3, 21 | 2, 5, 14 | 1, 3, 19 |
| 3 | 1, 12, 24 | 2, 8, 24 | 1, 12, 13 |
| 4 | 1, 6, 15 | 2, 5, 6 | 1, 6, 15 |
| 5 | 1, 21, 22 | 2, 5, 8 | 1, 13, 22 |
| 6 | 3, 17, 24 | 14, 17, 24 | 3, 20, 30 |
| 7 | 3, 6, 15 | 5, 6, 14 | 3, 6, 15 |
| 8 | 3, 10, 17 | 5, 14, 17 | 3, 10, 19 |
| 9 | 6, 10, 15 | 5, 6, 23 | 6, 10, 15 |
| 10 | 3, 6, 15 | 5, 6, 14 | 3, 6, 15 |
| 11 | 1, 6, 15 | 2, 5, 6 | 1, 6, 13 |
| 12 | 1, 3, 21 | 2, 5, 8 | 1, 3, 13 |
| 13 | 1, 3, 12 | 2, 5, 12 | 1, 3, 12 |
| 14 | 1, 3, 12 | 2, 7, 12 | 1, 3, 12 |

| \(p\) | \((r,s)=(1,4)\) | \((r,s)=(2,2)\) | \((r,s)=(2,3)\) |
| --- | --- | --- | --- |
| 0 | 2, 14, 21 | 2, 4, 7 | 7, 12, 16 |
| 1 | 2, 8, 13 | 2, 7, 11 | 7, 9, 29 |
| 2 | 2, 5, 14 | 2, 5, 11 | 7, 19, 25 |
| 3 | 2, 8, 13 | 2, 4, 12 | 9, 13, 29 |
| 4 | 2, 5, 27 | 2, 4, 5 | 6, 16, 32 |
| 5 | 2, 5, 8 | 2, 5, 27 | 9, 13, 29 |
| 6 | 14, 20, 24 | 4, 14, 28 | 7, 16, 20, 26 * |
| 7 | 5, 14, 19 | 4, 5, 6 | 6, 7, 16 |
| 8 | 5, 14, 19 | 5, 11, 14 | 7, 10, 19 |
| 9 | 5, 8, 20, 27 | 4, 5, 6 | 6, 10, 26 |
| 10 | 5, 14, 20 | 4, 5, 6 | 6, 7, 16 |
| 11 | 2, 5, 8 | 2, 4, 5 | 6, 13, 16 |
| 12 | 2, 5, 8 | 2, 5, 11 | 7, 9, 29 |
| 13 | 2, 5, 14 | 2, 4, 5 | 7, 12, 16 |
| 14 | 2, 14, 21 | 2, 4, 7 | 7, 12, 16 |


## 6. The only missing model assignment is impossible

The starred cell has

\[
(p,r,s)=(6,2,3),
\]

and its four candidate paths 7,16,20,26 have respective \(Q\) sets
\(K,G,I,E\). Their union omits exactly model 5. Suppose, then, that also
\(q=5\). By the explicit rule for selecting triangular models:

- \(P\) has actual triangular convex hull with vertices \(b,e,x\), so
  \(a,c\) are not vertices of the global convex hull.
- \(Q\) has actual triangular convex hull with vertices \(a,y,d\), so
  \(b,f\) are not vertices of the global convex hull.
- \(R\), in model 2, has \(x\) in the closed triangle of its other vertices,
  so \(x\) is not a vertex of the global convex hull.
- \(S\), in model 3, similarly makes \(y\) not a vertex of the global convex
  hull.

A vertex not extreme in one face is not extreme in the convex hull of all
vertices, since the same convex combination still witnesses nonextremality.
Thus six vertices \(a,b,c,f,x,y\) fail to be global hull vertices, leaving
only \(d,e\). An embedded three-dimensional polyhedral sphere has at least
four global hull vertices. This is a contradiction.

Every realizable assignment is therefore covered by the decision table. Its
selected path satisfies the strip conditions in Section 1 and gives the
required vertex unfolding. ∎

## 7. Role in the six-face lower bound

Together with the two seven-vertex six-face types and the cube treated in
[the other six-face cases](VERTEX_STRENGTHEN_LOWER.md), this completes the
geometric cases needed for the six-face positive theorem. The classification
of small polyhedral graphs, and hence the deduction of the sharp face lower
bound, is made in the accompanying main paper. The present theorem does not
assume that a nonconvex realization of a combinatorially convex graph is
geometrically convex.
