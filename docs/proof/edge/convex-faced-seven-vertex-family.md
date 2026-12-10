# An explicit family of seven-vertex convex-faced obstructions

This is a pen-and-paper existence proof. It uses no enumeration of trees,
numerical angle evaluation, or formalization. It does **not** prove the
global minimum counts. The separate [local minimum theorem](local-overlap-minima.md)
and [remaining global lower bound](convex-faced-minima.md) retain their stated scopes.

## Theorem

For every real number \(t\ge32\), the coordinates below define an embedded,
star-shaped polyhedral sphere with seven vertices, thirteen edges, and
eight strictly convex faces. Adjacent original faces are not coplanar.
It admits no connected, interior-disjoint edge unfolding, even when
boundary contacts and holes are permitted.

Moreover, each of the seven corner sectors used in the proof has angle
strictly greater than \(2\pi+\pi/8\).

## 1. The solid

Put

\[
\begin{aligned}
A&=(0,0,0),& B&=(1,0,0),& C&=(1,1,0),\\
P&=(t+1,1,-1),& Q&=(1-t,1,-1),\\
R&=(1-t,-t,1),& S&=(t+1,t,1).
\end{aligned}
\tag{1}
\]

The eight original faces, in the order used below, are

\[
\begin{array}{c|c|c|c}
0&PQAB&1&RSCA\\
2&RSB&3&RAB\\
4&SBC&5&PBC\\
6&PQC&7&QAC.
\end{array}
\tag{2}
\]

The order in (2) specifies each polygon's boundary; it need not orient
every face consistently outward.

### Embeddedness and convexity of the faces

Consider the two convex quadrilateral pyramids

\[
K_- = \operatorname{conv}\{P,Q,A,B,C\},\qquad
K_+ = \operatorname{conv}\{R,S,A,B,C\}.
\]

The base of \(K_-\) is the strictly convex trapezoid \(PQAB\) in
\(y+z=0\), and its apex is \(C\). Its other four faces are
\(PQC,QAC,ABC,PBC\). Indeed, in coordinates \((x,y)\) on the base plane,
the two parallel sides have endpoints \((0,0),(1,0)\) and
\((1-t,1),(1+t,1)\); both have positive length.

The base of \(K_+\) is the strictly convex trapezoid \(RSCA\) in
\(x-y-z=0\), and its apex is \(B\). Using the plane basis
\((1,1,0),(1,0,1)\), its parallel sides have endpoints \((0,0),(1,0)\)
and \((-t,1),(t,1)\). Its other four faces are
\(RSB,SBC,ABC,RAB\).

The first pyramid lies in \(z\le0\), the second in \(z\ge0\), and each
meets \(z=0\) exactly in the filled triangle \(ABC\). They therefore
intersect exactly in that common face. Gluing the two convex balls along
this triangular disk gives a ball whose boundary has precisely the eight
faces in (2). This proves embeddedness and strict convexity of every
original face. Any point in the relative interior of \(ABC\) is interior
to their union and sees the whole union, by convexity of each pyramid;
the solid is star-shaped.

Faces within either pyramid are not coplanar. Along the three remaining
joins, the incident face planes are, respectively,

\[
\begin{array}{c|c|c}
\text{edge}&\text{one incident plane}&\text{other incident plane}\\
AB&y+z=0&y+tz=0\\
AC&x-y-z=0&x-y-tz=0\\
BC&x+tz=1&x-tz=1.
\end{array}
\]

These are distinct for \(t\ge32\). The edge list is

\[
PQ,PB,PC,QA,QC,RS,RA,RB,SB,SC,AB,AC,BC.
\tag{3}
\]

Thus \((V,E,F)=(7,13,8)\). Its abstract graph is two square-pyramid graphs
glued along the triangular clique \(ABC\); deleting at most two vertices
leaves each pyramid graph connected and leaves at least one common
vertex. Hence the whole graph is simple and three-connected. In
particular, it satisfies the topological-convexity convention used in
this project.

## 2. A uniform bound for the corner angles

Write \(e_3=(0,0,1)\). The four remote vertices have the convenient form

\[
P=C+tB-e_3,\quad Q=C-tB-e_3,\quad
R=B-tC+e_3,\quad S=B+tC+e_3.
\]

Every ray from \(A,B,C\) to one of these remote vertices is

\[
v=tw+r,\qquad w\in\{B,-B,C,-C\},\qquad |r|\le\sqrt3<2.
\tag{4}
\]

Since \(|w|\ge1\), the component of \(v\) in the direction \(w\) is
greater than \(t-2\), while its perpendicular component has length less
than \(2\). Its angular deviation from \(w\) is consequently

\[
\angle(v,w)
<\arctan\!\left(\frac{2}{t-2}\right)
\le\arctan(1/15)<1/15<\frac{\pi}{32}.
\tag{5}
\]

The last comparison uses only \(\pi>3\). Set \(\delta=\pi/32\).
Replacing one ray by its direction in (4) changes an angle by less than
\(\delta\); replacing two changes it by less than \(2\delta\), by the
triangle inequality for angular distance on the unit sphere.

Let \(\theta_{i,v}\) be the interior angle of face \(i\) at vertex \(v\).
The fixed rays among \(A,B,C\) have directions along the sides of the
right isosceles triangle \(ABC\). Thus (5) immediately gives the following
table. A row with entries \(L,m\) means
\(\theta_{i,v}>L-m\delta\).

| Face and vertex | Comparison angle \(L\) | Error coefficient \(m\) |
|---|---:|---:|
| \((0,A),(0,B)\) | \(\pi\) | 1 |
| \((1,A),(1,C)\) | \(\pi\) | 1 |
| \((2,B)\) | \(\pi\) | 2 |
| \((3,A)\) | \(3\pi/4\) | 1 |
| \((3,B)\) | \(\pi/4\) | 1 |
| \((4,B)\) | \(\pi/4\) | 1 |
| \((4,C)\) | \(3\pi/4\) | 1 |
| \((5,B),(5,C)\) | \(\pi/2\) | 1 |
| \((6,C)\) | \(\pi\) | 2 |
| \((7,A)\) | \(3\pi/4\) | 1 |
| \((7,C)\) | \(\pi/4\) | 1 |

For example, at \(C\), the rays of face \(4=SBC\) point toward \(B\)
and \(S\). Their comparison directions are \((0,-1,0)\) and \(C\),
whose angle is \(3\pi/4\). At \(B\), face \(2=RSB\) uses two long
rays with opposite comparison directions \(-C,C\), accounting for its
error coefficient 2. All other rows follow in the same way.

The seven consecutive sectors needed below have these lower bounds:

| Vertex | Consecutive faces | Sector angle is greater than |
|---|---|---:|
| \(A\) | \(0,7,1\) | \(11\pi/4-3\delta\) |
| \(C\) | \(1,7,6\) | \(9\pi/4-4\delta\) |
| \(A\) | \(0,3,1\) | \(11\pi/4-3\delta\) |
| \(B\) | \(0,3,2\) | \(9\pi/4-4\delta\) |
| \(B\) | \(0,5,4,2\) | \(11\pi/4-5\delta\) |
| \(C\) | \(1,4,5\) | \(9\pi/4-3\delta\) |
| \(C\) | \(4,5,6\) | \(9\pi/4-4\delta\) |

Every entry is at least \(17\pi/8=2\pi+\pi/8\). Since the estimates
are strict, all seven sectors have angle strictly greater than this.

## 3. Seven necessary cuts

In any interior-disjoint development, two convex faces joined along an
edge must lie on opposite sides of its line. Therefore a consecutive
uncut fan at a vertex develops into consecutive angular sectors about
one common point. If the total exceeds \(2\pi\), two face interiors
overlap arbitrarily close to that point. Every sector in the preceding
table must consequently have at least one of its internal hinges cut.

Reading those hinges from (2) gives

\[
\begin{array}{ll}
AQ\text{ or }AC\text{ is cut},& AC\text{ or }CQ\text{ is cut},\\
AB\text{ or }AR\text{ is cut},& AB\text{ or }BR\text{ is cut},\\
BP\text{ or }BC\text{ or }BS\text{ is cut},\\
CS\text{ or }BC\text{ is cut},& BC\text{ or }CP\text{ is cut}.
\end{array}
\tag{6}
\]

These seven implications are geometric necessities, not a finite search
through possible unfoldings.

## 4. The forced cycle

The first two clauses force a cut path from \(A\) to \(C\): either the
edge \(AC\), or the two-edge path \(AQC\). The next two force a cut path
from \(A\) to \(B\): either \(AB\), or \(ARB\).

If \(BC\) is cut, it is already a cut path from \(B\) to \(C\).
Otherwise the last two clauses force both \(CS\) and \(CP\), and the
fifth clause forces \(BP\) or \(BS\). Thus there is a cut path \(BPC\)
or \(BSC\).

The three paths have pairwise disjoint interiors: their possible
intermediate vertices are \(Q\), \(R\), and one of \(P,S\). Their union
is therefore a simple cycle of cut edges.

A simple edge cycle on the polyhedral sphere separates faces on its two
sides. If all its edges are cut, the retained whole-edge face adjacency
graph cannot be connected. This contradicts the definition of an edge
unfolding. Equivalently, after restricting any proposed layout to a dual
spanning tree, its primal cut edges are a spanning tree and cannot contain
this cycle. The contradiction proves the theorem. \(\square\)

## 5. A concrete integer instance and the precise conclusion

Taking \(t=32\) gives

\[
P=(33,1,-1),\quad Q=(-31,1,-1),\quad
R=(-31,-32,1),\quad S=(33,32,1),
\]

with \(A,B,C\) as in (1). It has the same incidence type as the
[earlier integer construction](convex-faced-seven-vertices.md), under
\((P,Q,R,S,A,B,C)=(0,1,2,3,4,5,6)\), but different coordinates.
The earlier exact certificates continue to refer to their original
coordinates and are not being repurposed as certificates for this family.

The theorem establishes the global upper bounds
\(V_{\min}\le7\), \(E_{\min}\le13\), and \(F_{\min}\le8\).
The separate local lower-bound theorem makes these counts sharp for
unavoidable **1-local** overlap. To make them sharp for arbitrary global
overlap still requires proving unfoldability of every eligible surface
with \(V\le6\) or \(F\le7\), or finding a smaller counterexample.
