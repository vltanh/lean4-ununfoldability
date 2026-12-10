# Sharp minima for unavoidable 1-local overlap

Research note, 2026-12-10. The verification below uses exact integer arithmetic;
no Lean build, compilation, elaboration, or kernel check was performed.

## Result and scope

**Every eligible convex-faced polyhedral sphere with at most six vertices or
at most seven faces has a cut tree for which every vertex sector has angle at
most $2\pi$.** Here eligibility means an embedded polyhedral sphere with
positive-area convex polygonal faces and a simple three-connected original
graph. Flat face corners and adjacent coplanar faces are allowed. Cuts use
original edges and leave all original faces intact.

The [seven-vertex construction](convex-faced-seven-vertices.md) has counts
$(V,E,F)=(7,13,8)$, and every cut tree leaves a sector of angle greater than
$2\pi$. Consequently the separate minima for **unavoidable 1-local overlap**
are exactly

$$
\boxed{V_{\mathrm{local}}=7,\qquad E_{\mathrm{local}}=13,
       \qquad F_{\mathrm{local}}=8.}
$$

The same minima hold in the star-shaped subclass, because that construction is
star-shaped and the lower bound applies to the larger class.

This result does **not** settle the minima for edge-ununfoldability. A tree
whose vertex sectors all have angle at most $2\pi$ can still have overlaps
between faces that do not belong to a common sector. Thus a smaller global
obstruction remains possible. The [main minima note](convex-faced-minima.md)
tracks that separate question.

The proof combines a short geometric reduction with an exhaustive certificate
on **46 incidence types**. Census completeness is inherited from the
[existing incidence reduction](convex-faced-minima.md#3-current-46-type-target-and-the-historical-314-type-envelope);
the new checker independently verifies the local finite claim on every selected
map. It does not formally prove the census completeness or a theorem about
actual surfaces in Lean.

## 1. Sectors and the local criterion

Let $T$ be a spanning tree of the primal graph, interpreted as the cut edges.
Its complementary dual edges form a tree, so the intact faces have a connected
planar development. At an original vertex $v$, deleting the cut edges from its
cyclic face link splits the incident faces into consecutive sectors. Each sector
becomes one vertex of the abstract cut surface.

Developing such a sector places its convex faces in consecutive angular wedges.
If their total angle exceeds $2\pi$, two face interiors overlap near its vertex.
If the total is at most $2\pi$, the wedges have disjoint interiors, and convexity
keeps each entire face inside its own wedge. Equality permits coincident
boundary rays. This is the 1-local criterion used by Lubiw and Lucier [LL].
The claim here concerns vertices of the abstract cut surface; intersections
between different sectors are part of the remaining global problem.

Normalize every corner angle by $\pi$ and write $x_{v,f}$ for the corner of
face $f$ at vertex $v$. Convexity and the polygon angle formula give

$$
0<x_{v,f}\le1,
\qquad
\sum_{v\in f}x_{v,f}=|f|-2.
\tag{1}
$$

Write $a_v=\sum_{f\ni v}x_{v,f}$. A vertex is negative-curvature precisely when
$a_v>2$. Every sector at any other vertex automatically has angle at most two.
Also, a sector containing at most two faces automatically has angle at most
two, even when one or both corners are flat.

## 2. At most three vertices need local cuts

### At least three vertices have positive curvature

Summing (1) and using Euler's identity gives

$$
\sum_v a_v=2E-2F=2(V-2),
\qquad
\sum_v(2-a_v)=4.
$$

Each individual curvature $2-a_v$ is strictly less than two, because every
corner angle is positive. Two positive terms cannot sum to four, and adding
nonpositive terms cannot increase that sum. Therefore at least three vertices
have positive curvature. This observation also appears in Lucier's thesis,
Section 4.3.1 [L]. In particular, a surface with $V\le6$ has at most three
negative-curvature vertices.

### Trivalent vertices have nonnegative curvature

At a trivalent vertex, let $u,v,w$ be the three unit edge directions. The three
convex face angles are the usual angles between these pairs. The spherical
distance triangle inequality applied through $-u$ gives

$$
\angle(v,w)\le\angle(v,-u)+\angle(-u,w)
             =2\pi-\angle(u,v)-\angle(u,w).
$$

Their sum is at most $2\pi$. This argument includes flat corners.

### Seven faces also permit at most three negative vertices

If $V\ge7$ and $F\le7$, minimum degree three and Euler give

$$
\sum_v(\deg(v)-3)=2E-3V=2F-4-V\le3.
$$

Every nontrivalent vertex contributes at least one to this nonnegative sum.
There are therefore at most three nontrivalent vertices, and hence at most
three negative-curvature vertices. The case $V\le6$ was already covered.

Thus in the entire range $V\le6$ or $F\le7$, the negative set $N$ satisfies

$$
N\subseteq\{v:\deg(v)\ge4\},
\qquad |N|\le\min(3,V-3).
\tag{2}
$$

## 3. Complete incidence and cut-tree reduction

There are 44 polyhedral incidence types with $F\le7$, obtained by dualizing
the complete census with $V\le7$. Exactly two additional types have $V\le6$
and $F>7$: the two six-vertex triangulations, each with eight faces. This gives
46 types in the union of the required ranges.

The checker reads all these maps, verifies their face boundaries, edge
incidences, cyclic vertex links, minimum degree, and Euler counts, then
enumerates all primal spanning trees and all sets (2). It does not sample
geometric coordinates or assume that a numerical net is universal.

| Exhaustive item | Count |
| --- | ---: |
| Incidence maps with $V\le6$ or $F\le7$ | 46 |
| Primal spanning trees across these maps | 28,277 |
| Possible negative sets satisfying (2) | 214 |
| Sets admitting a tree with at most two faces per negative-vertex sector | 198 |
| Remaining negative sets | 16 |
| Minimal possible patterns of excessive sectors in those cases | 530 |
| Exact integer contradiction certificates | 68 |

The first 198 cases are immediate from the two-face bound. For the remaining
16, all marked vertices would have to be genuinely negative; otherwise their
actual smaller negative set belongs to a separately checked case.

| Map | Negative sets requiring angle inequalities | Certificates | Minimal patterns |
| --- | ---: | ---: | ---: |
| CF006 | 2 | 2 | 2 |
| CF007 | 1 | 9 | 45 |
| CF008 | 8 | 8 | 8 |
| CF009 | 4 | 48 | 474 |
| CF017 | 1 | 1 | 1 |
| **Total** | **16** | **68** | **530** |

No symmetry identification is needed for this table: each listed negative
set is checked on its actual labeled face map.

## 4. Why the finite certificates prove the universal statement

Fix a remaining pair consisting of a map and a proposed negative set $N$.
Consider every cut tree that has cut degree at least two at every vertex in
$N$. Other trees cannot avoid a local overlap at those vertices.

For each considered tree, list its sectors at vertices of $N$ that contain
at least three faces. Such a list is a **tree clause**: if the tree fails the
local test, at least one listed sector must have normalized angle greater
than two. Sectors of at most two convex faces cannot cause its failure.
Deleting a clause that contains another clause preserves this logical
condition.

Suppose every tree failed the local test. The set of all sectors whose actual
angle exceeds two would meet every tree clause. It would therefore contain
an inclusion-minimal hitting set $H$. The checker constructs every such $H$
by finite set operations. At each step, a current hitting set that misses the
next clause is extended by each member of that clause; supersets of smaller
current hitting sets are discarded. Induction on the clauses proves that
this enumerates all inclusion-minimal hitting sets.

For every resulting $H$, a supplied certificate uses some sectors in $H$
and, when needed, the full angle sums at vertices of $N$. All these selected
quantities are strictly greater than two. With positive integer weights
$\lambda_b$, their weighted sum satisfies

$$
L=\sum_b\lambda_b\sum_{(v,f)\in b}x_{v,f}
  >2\sum_b\lambda_b.
\tag{3}
$$

The certificate supplies integer face weights $\mu_f$ and nonnegative integer
corner weights $p_{v,f},q_{v,f}$ for the exact coefficient identity

$$
L=
\sum_f\mu_f\sum_{v\in f}x_{v,f}
+\sum_{v,f}p_{v,f}x_{v,f}
-\sum_{v,f}q_{v,f}x_{v,f}.
$$

The checker verifies that identity at every individual corner. It then checks

$$
\sum_f\mu_f(|f|-2)+\sum_{v,f}p_{v,f}
\le2\sum_b\lambda_b.
\tag{4}
$$

Using (1), with even the weaker lower bound $x_{v,f}\ge0$, shows that the
left side of (4) bounds $L$ from above. This contradicts (3). Thus no actual
bad-sector set can meet every tree clause. Some cut tree passes the complete
local sector test.

### A representative certificate

For CF007 the face cycles, in order, are

```text
034, 145, 235, 125, 035, 045, 1234.
```

One of its nine certificates excludes these three simultaneous inequalities:

$$
\begin{aligned}
x_{3,0}+x_{3,2}+x_{3,4}&>2,\\
x_{4,0}+x_{4,1}+x_{4,5}&>2,\\
x_{5,2}+x_{5,3}+x_{5,4}+x_{5,5}&>2.
\end{aligned}
$$

Adding them gives a quantity strictly greater than six. But its corners in
each of the four triangles numbered $0,2,4,5$ sum to at most one, and its two
remaining corners $x_{4,1},x_{5,3}$ are each at most one. The same quantity
is at most six. Every supplied certificate has this form of exact weighted
angle accounting; some use different integer weights or negative face
multipliers. No optimizer output is trusted without the coefficient check.

## 5. Sharpness and replay

The lower result rules out unavoidable 1-local overlap whenever $V\le6$ or
$F\le7$. Any local obstruction must therefore have $V\ge7$ and $F\ge8$;
Euler gives $E=V+F-2\ge13$. The exact $(7,13,8)$ construction attains all three
bounds simultaneously.

Run the independent replay from the repository root:

```bash
python scripts/edge/local_overlap_minima.py
```

The [production checker](../../../scripts/edge/local_overlap_minima.py) uses
only Python's standard library and integer arithmetic. The
[certificate data](../../../data/edge/local_overlap_minima.json.gz) include
all 46 face maps and all 68 identities. Their structural digest excludes
unrelated census status labels, so later edits to those labels do not change
the mathematical input. The checker compares every supplied map with the
selected census map and reconstructs all trees, cases, and hitting sets.

The separate
[discovery script](../../../scripts/edge/discovery/discover_local_overlap_minima.py)
uses SciPy to find candidate dual weights and then runs the exact replay before
writing them. SciPy is unnecessary for verification. The checked report has
SHA-256

```text
c936dc9c9863311f564e417d0607f212acdf6ecb75aa0491a650c743bb9c0350
```

This is a complete local-sector exclusion on the stated census and a sharp
local-obstruction result for the stated geometric class, subject to the census
coverage described above. It supplies no global nonoverlap theorem and no
kernel-checked Lean theorem.

## Sources

- **[LL]** Anna Lubiw and Brendan Lucier, *Local Overlaps in Unfoldings of
  Polyhedra*, workshop paper (2005/2006), Section 1: the convex-face 1-local
  angle criterion. [Primary PDF](https://cs.uwaterloo.ca/~alubiw/papers/localunf.pdf).
- **[L]** Brendan Lucier, *Unfolding and Reconstructing Polyhedra*, University
  of Waterloo M.Math. thesis (2006), Sections 4.2 and 4.3.1: local overlaps and
  the three-positive-curvature-vertices observation.
  [University PDF](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/a6fcf674-1587-4f72-a74f-ca50ece1d230/content).
