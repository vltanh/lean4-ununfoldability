# An exact, unbounded number of required unfolding components

**Pen-and-paper research draft.** The number of pieces required by a vertex
unfolding can grow linearly with the number of faces.

Let \(\nu(P)\) be the minimum number of connected components of the retained
original hinge structure in a nonoverlapping planar placement of all intact
faces of \(P\). Each component may retain original vertex or edge connections,
with the usual noncrossing condition at vertices. Unrelated accidental
contacts do not count as retained hinges.

## Theorem

For every integer \(k\ge1\), there is an embedded, topologically convex
polyhedron \(P_k\), with integer coordinates after one uniform scaling, such
that

\[
\boxed{
V(P_k)=12k,\quad E(P_k)=18k,\quad F(P_k)=6k+2,\quad
\nu(P_k)=k+1.
}
\]

Every vertex has degree three. Faces are maximal connected planar pieces;
no artificial seams between coplanar faces are counted. Thus no constant
number of pieces suffices throughout this class. The construction gives
\(\nu(P_k)=(F(P_k)+4)/6\). Global star-shapedness is not asserted for \(k>1\).

## 1. Assemble a chain of the original solids

Let \(P\) denote the solid in [the twelve-vertex proof](VERTEX_COUNTEREXAMPLE.md),
and write \(P^{(i)}=P+(0,80i,0)\), for \(0\le i<k\).

For each \(i>0\), truncate its lower white tip at \(y=80i-40\).
For each \(i<k-1\), truncate its upper white tip at \(y=80i+40\).
The first lower tip and the last upper tip are retained.

The upper cut triangle of copy \(i\), identical to the lower cut triangle of
copy \(i+1\), has vertices

\[
C_i=(0,80i+40,8),\qquad
N_\sigma^{(i)}
  =\left(\frac{8\sigma}{9},80i+40,\frac{56}{9}\right),
\quad \sigma=\pm1.
\]

These formulas follow by intersecting the edges \(G_+G_-\) and
\(G_+E_{\sigma,+}\) with the cutting plane. Consecutive truncated solids meet
in exactly this triangle; nonconsecutive solids are disjoint. Their interiors
lie in disjoint successive \(y\)-slabs.

Each truncated solid is a ball: the cuts remove only small convex
neighborhoods of the two degree-three tips, far from every mixed vertex.
Gluing balls successively along these boundary triangles gives another ball.
Its boundary is therefore an embedded sphere.

The corresponding \(Q_+\) faces lie in the common plane \(z=8-2x\), and the
\(Q_-\) faces lie in \(z=8+2x\). Merge each chain of coplanar faces into a
single polygon. The points \(C_i\) then lie inside the single straight edge
between the two merged polygons and are suppressed as vertices.

## 2. Exact vertices, faces, and incidences

The remaining vertices are:

- All translated \(A_{\sigma\tau}^{(i)},E_{\sigma\tau}^{(i)},K_\sigma^{(i)}\):
  ten per copy.
- The two outer tips \(G_-^{(0)}\) and \(G_+^{(k-1)}\).
- The two points \(N_+^{(i)},N_-^{(i)}\) at each of the \(k-1\) joints.

Their number is \(10k+2+2(k-1)=12k\). Multiplication of all coordinates by
nine makes every vertex integral.

There are two merged light polygons \(Q_+,Q_-\). For each sign \(\sigma\),
its boundary, starting at the upper outer tip, is

\[
\begin{split}
&G_+^{(k-1)},\ G_-^{(0)},\\
&E_{\sigma,-}^{(0)},A_{\sigma,-}^{(0)},
 A_{\sigma,+}^{(0)},E_{\sigma,+}^{(0)},N_\sigma^{(0)},\\
&E_{\sigma,-}^{(1)},A_{\sigma,-}^{(1)},
 A_{\sigma,+}^{(1)},E_{\sigma,+}^{(1)},N_\sigma^{(1)},\ \ldots,\\
&E_{\sigma,-}^{(k-1)},A_{\sigma,-}^{(k-1)},
 A_{\sigma,+}^{(k-1)},E_{\sigma,+}^{(k-1)}.
\end{split}
\]

For \(k=1\), omit all joint vertices. Each merged polygon has \(5k+1\)
vertices and is a simple disk: it is the union of successive truncated
polygons along complete boundary edges.

The other light faces are \(T_\tau^{(i)}\), two per copy. The two outer ones
remain triangles. Every other one is a convex trapezoid obtained by cutting
off its original tip. The four dark faces \(R_\pm^{(i)},S_\pm^{(i)}\) of each
copy are unchanged. Therefore \(F=2+2k+4k=6k+2\).

The original incidences remain within each block. At a joint, the only new
adjacency is the edge \(N_+^{(i)}N_-^{(i)}\) between
\(T_+^{(i)}\) and \(T_-^{(i+1)}\). Each \(N_\sigma^{(i)}\) is incident to
that pair and to \(Q_\sigma\). The two merged \(Q\) faces share exactly the
one outer-tip-to-outer-tip edge. No pair of faces acquires a second
intersection: the other faces belong to disjoint slab interiors, except for
the just-listed joint contacts.

Thus every face is a disk and every face pair meets in at most one edge or
one vertex, establishing topological convexity. Every vertex has degree
three, so \(E=3V/2=18k\). Euler's formula also gives
\(12k-18k+(6k+2)=2\).

## 3. At least \(k+1\) components are necessary

Let \(W\) contain all light faces. For each \(i\), let
\(D_i=\{R_+^{(i)},R_-^{(i)},S_+^{(i)},S_-^{(i)}\).
These \(k+1\) groups partition all faces.

Different dark groups have no common original vertex. A connection between
\(D_i\) and \(W\) could only occur at one of that copy's original eight mixed
vertices \(A_{\sigma\tau}^{(i)},E_{\sigma\tau}^{(i)}\).

The original obstruction survives truncation and merging:

- All local face sectors at mixed vertices are unchanged. The strict
  angle-sum obstruction is unchanged, including when a triangle becomes
  a trapezoid.
- At an \(A\)-vertex, the hexagon-pair proof puts a dark-face vertex inside
  the original \(Q\) face at an ordinate between \(5\) and \(11\), or
  between \(-11\) and \(-5\), relative to its copy's center. The cuts at
  \(\pm40\) leave every such witness and an open neighborhood intact.
  Merging can only enlarge the fixed face.
- At an \(E\)-vertex, the fixed reflex face is the unchanged dark \(R\)
  face. Its witness is another mixed vertex of the light \(Q\) face;
  that vertex survives both truncation and merging.

Every original \(W\)-\(D_i\) connection therefore still forces overlapping
interiors, under every rotation and both orientation choices. Every
nonoverlapping layout has separate hinge components for \(W\) and every
nonempty \(D_i\). Thus \(\nu(P_k)\ge k+1\).

## 4. Exactly \(k+1\) components suffice

Place the merged light faces on opposite sides of their common straight
edge using the isometric coordinates \((u,v)=(\sqrt5\,x,y)\) on each face.
The metric on either supporting plane is \(5\,dx^2+dy^2\).
The first face lies in \(0\le u\le5\sqrt5\); the second lies in
\(-5\sqrt5\le u\le0\). Their interiors are disjoint and they remain joined
along their full common edge \(u=0\).

Attach each \(T_\tau^{(i)}\) to \(Q_+\) only at

\[
E_{+,\tau}^{(i)}
\longmapsto(5\sqrt5,80i+3\tau).
\]

For its untruncated triangle, place the other two vertices at

\[
\begin{aligned}
E_{-,\tau}^{(i)}
&\longmapsto(5\sqrt5,80i+13\tau),\\
G_\tau^{(i)}
&\longmapsto(5\sqrt5+5\sqrt{85},80i+8\tau).
\end{aligned}
\]

The base has length \(10\) and the other sides length \(5\sqrt{86}\),
exactly as in the original triangle, so this is a rigid planar placement.
For a truncated face, retain only its corresponding trapezoidal subset.

Every such face lies in \(u\ge5\sqrt5\), with interior strictly to the right.
Its vertical interval is \([80i+3,80i+13]\) for \(\tau=+\), or
\([80i-13,80i-3]\) for \(\tau=-\). These intervals are pairwise disjoint.

On \(u=5\sqrt5\), the merged \(Q_+\) meets these intervals only at their
selected attachment vertices: its only points on that line are the
\(E_{+,\pm}^{(j)}\), at ordinates \(80j\pm3\).
Thus the light group is one connected nonoverlapping piece. Its point hinges
are at distinct vertices, so their connections do not cross.

Each dark group is the image under the original symmetry
\((x,y,z)\mapsto(y,x,-z)\) and translation of the untruncated four-face
light group. The \(k=1\) placement above therefore unfolds every \(D_i\)
into one piece. Translating the \(k+1\) pieces far apart proves
\(\nu(P_k)\le k+1\), completing the theorem.

## Status and relation to prior results

The argument uses the established twelve-vertex pairwise obstruction as a
local building block. Its new assertion is the exact all-\(k\) component
count with explicit size formulas. The original twelve-vertex example
itself has \(\nu=2\).

The 2011 paper already displays a two-piece unfolding for its twenty-vertex
example. No novelty is asserted for the general idea of joining obstruction
gadgets; the explicit family, retained-face convention, merged-face counts,
and matching \(k+1\)-piece layouts are proved here.

No Lean is used.

