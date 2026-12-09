# Further positive results for six-face polyhedra

Pen-and-paper research draft. All original faces remain intact. These
arguments use the strip lemmas in VERTEX_SMALL_CASES.md, together with the
following strengthening: if a quadrilateral has one reflex or flat corner,
**every pair among its other three vertices is strip-admissible**. Its convex
hull is a triangle, and any pair of vertices of a triangle can be its unique
leftmost and rightmost points. A strictly convex quadrilateral permits both
opposite pairs.

In each displayed face path, the intervening letter is the retained vertex
hinge. Put the listed faces in successive strips, using the chosen vertices
as unique extrema. An endpoint face needs only its one listed hinge to be an
exposed hull vertex. The hinge labels in each path below are distinct, so
the original cyclic connections do not cross.

## 1. Four quadrilaterals and two triangles on seven vertices

**Theorem.** Every embedded topologically convex realization of the following
face complex is vertex-unfoldable:

\[
\begin{array}{ll}
Q_1=(A,B,F,D),&Q_2=(A,C,G,E),\\
Q_3=(B,C,G,F),&Q_4=(D,E,G,F),\\
X=(A,E,D),&Y=(A,C,B).
\end{array}
\]

This is the combinatorial cube with one edge contracted.

### Opposite-pair choices

Choose one strip-admissible opposite pair in each quadrilateral. Encode the
choices by four bits:

| Face | Bit 0 | Bit 1 |
| --- | --- | --- |
| \(Q_1\) | \(AF\) | \(BD\) |
| \(Q_2\) | \(AG\) | \(CE\) |
| \(Q_3\) | \(BG\) | \(CF\) |
| \(Q_4\) | \(DG\) | \(EF\) |

Two combinatorial symmetries act on these bits:

\[
(a,b,c,d)\longmapsto(b,a,1-c,1-d),\qquad
(a,b,c,d)\longmapsto(a,b,d,c).
\]

They arise respectively from exchanging \(B,C\), \(D,E\), \(F,G\), and
from exchanging \(B,D\), \(C,E\).

The following five rows cover twelve of the sixteen bit assignments.
Every path is checked simply by reading its two hinge vertices in each
internal quadrilateral.

| Representative | Its full symmetry orbit | Strip path |
| --- | --- | --- |
| 0001 | 0001, 0010 | \(Q_1-F-Q_4-E-X-A-Q_2-G-Q_3-B-Y\) |
| 0100 | 0100, 1011 | \(Q_3-G-Q_4-D-X-E-Q_2-C-Y-A-Q_1\) |
| 0101 | 0101, 0110, 1001, 1010 | \(X-A-Q_1-F-Q_4-E-Q_2-C-Y-B-Q_3\) |
| 1100 | 1100, 1111 | \(X-E-Q_2-C-Y-B-Q_1-D-Q_4-G-Q_3\) |
| 1101 | 1101, 1110 | \(Q_4-E-Q_2-C-Y-A-X-D-Q_1-B-Q_3\) |

The remaining assignments are 0000, 0011, 1000, 0111. Applying the first
symmetry if needed makes the assignment \(a000\), with \(a\in\{0,1\}\).
If any of \(Q_2,Q_3,Q_4\) is strictly convex, flip its bit; the result
belongs to the preceding table.

It remains to consider \(Q_2,Q_3,Q_4\) with respective reflex or flat
vertices

\[
r_2\in\{C,E\},\qquad r_3\in\{C,F\},\qquad r_4\in\{E,F\}.
\]

The extra hull-pair choices give the following six exhaustive cases.

| \(a\) | Condition | Strip path |
| --- | --- | --- |
| 0 | \(r_3=C\) | \(Q_1-F-Q_3-B-Y-A-Q_2-G-Q_4-D-X\) |
| 0 | \(r_3=F,\ r_4=E\) | \(Q_1-F-Q_4-D-X-A-Q_2-G-Q_3-B-Y\) |
| 0 | \(r_3=r_4=F,\ r_2=C\) | \(Q_2-E-X-D-Q_4-G-Q_3-B-Y-A-Q_1\) |
| 0 | \(r_3=r_4=F,\ r_2=E\) | \(Q_2-C-Y-B-Q_3-G-Q_4-D-X-A-Q_1\) |
| 1 | \(r_2=E\) | \(Q_2-C-Y-A-X-D-Q_1-B-Q_3-G-Q_4\) |
| 1 | \(r_2=C\) | \(Q_2-E-X-A-Y-B-Q_1-D-Q_4-G-Q_3\) |

For example, in the first row \(Q_3\) uses the adjacent pair \(FB\).
Both vertices belong to its triangular hull because its exceptional corner
is \(C\). Every other non-opposite pair in the table is justified in
exactly this way. An exceptional endpoint face is attached at a hull
vertex. Thus every listed placement is valid, proving the theorem.

## 2. One pentagon, two quadrilaterals, three triangles on seven vertices

**Theorem.** Every embedded topologically convex realization with faces

\[
\begin{gathered}
P=(A,C,B,D,E),\\
Q=(O,H,A,E),\qquad R=(O,D,B,H),\\
T=(O,E,D),\qquad U=(A,H,C),\qquad W=(B,C,H)
\end{gathered}
\]

has a vertex unfolding.

The pentagon has at least three strictly exposed hull vertices. We place it
at one end of a strip layout of the remaining five faces.

A useful device is a **strip cycle**. List a closed cycle of five distinct
vertices, with the five side faces assigned to its five edges. If each face
admits its assigned pair as strip extrema, cut the cycle at any selected
vertex and lay it out as a chain. Copies of the cut vertex become the two
extreme points. If at least three cycle vertices belong to \(P\), one of
them is exposed in \(P\), since any two three-element subsets of the five
pentagon vertices intersect. Attach \(P\) to the corresponding endpoint.

Choose admissible diagonals of \(Q,R\), with bit conventions

\[
Q:\ 0=OA,\ 1=HE;\qquad R:\ 0=OB,\ 1=DH.
\]

If their bits differ, use the following strip cycles:

| Bits | Vertex cycle | Faces in the same order |
| --- | --- | --- |
| 01 | \(O,A,C,H,D,O\) | \(Q,U,W,R,T\) |
| 10 | \(O,B,C,H,E,O\) | \(R,W,U,Q,T\) |

Each cycle contains three vertices of \(P\), so the preceding device applies.
If the bits agree and either quad is strictly convex, flip that bit.

For bits 00, both quads can therefore be assumed concave or flat, with
exceptional corners \(r_Q\in\{H,E\}\), \(r_R\in\{D,H\}\). If \(r_Q=H\),
use the cycle
\[
O,E,A,C,B,O
\quad\text{with faces}\quad T,Q,U,W,R.
\]
If \(r_R=H\), use the cycle
\[
O,A,C,B,D,O
\quad\text{with faces}\quad Q,U,W,R,T.
\]
Both contain four pentagon vertices. The only remaining case is
\(r_Q=E,\ r_R=D\). For each of the three possible attachment vertices
\(A,B,C\), the following path unfolds the five side faces:

| Attachment vertex of \(P\) | Side-face path |
| --- | --- |
| \(A\) | \(A-Q-H-U-C-W-B-R-O-T\) |
| \(B\) | \(B-R-H-W-C-U-A-Q-O-T\) |
| \(C\) | \(C-U-A-Q-H-W-B-R-O-T\) |

The pair used at each exceptional quad avoids its exceptional corner.
At least one of \(A,B,C\) is exposed in \(P\), so one of these paths applies.

For bits 11, the exceptional corners are
\(r_Q\in\{O,A\}\), \(r_R\in\{O,B\}\). If \(r_Q=O\), use
\[
E,A,C,H,D,E
\quad\text{with faces}\quad Q,U,W,R,T.
\]
If \(r_R=O\), use
\[
D,B,C,H,E,D
\quad\text{with faces}\quad R,W,U,Q,T.
\]
Again four pentagon vertices occur. In the last case \(r_Q=A,\ r_R=B\),
use one of the following three paths:

| Attachment vertex of \(P\) | Side-face path |
| --- | --- |
| \(A\) | \(A-U-C-W-H-Q-O-R-D-T\) |
| \(B\) | \(B-W-C-U-H-Q-O-R-D-T\) |
| \(D\) | \(D-R-O-T-E-Q-H-U-C-W\) |

At least one of \(A,B,D\) is exposed in \(P\). This exhausts the four
diagonal choices and proves the theorem. Every hinge list uses distinct
original vertices, including the degree-four vertex \(H\).

## 3. Every geometric cube vertex-unfolds

**Theorem.** Every embedded topologically convex polyhedron with the
combinatorial type of a cube has a vertex unfolding, allowing concave or
flat quadrilateral corners.

Use binary vertex labels \(0,\ldots,7\), with the cycles

\[
\begin{array}{lll}
F_0=(0,2,6,4),&F_1=(1,3,7,5),&F_2=(0,1,5,4),\\
F_3=(2,3,7,6),&F_4=(0,1,3,2),&F_5=(4,5,7,6).
\end{array}
\]

### 3.1 At most four faces can have nonconvex or flat corners

At a degree-three vertex, no two incident faces can have reflex or flat
corners. Such faces share an edge; a reflex or flat corner includes the ray
opposite that edge in its interior or boundary. If both faces did this,
their intersection would continue past the endpoint along that ray,
contrary to the required single-edge intersection. Thus exceptional corners
on different quadrilaterals have distinct vertex labels.

The vertices span three-dimensional space, and their convex hull has at
least four vertices. None of those hull vertices is a reflex or flat corner
of an incident face: a nonconvex quadrilateral corner lies in the triangle
of its other three vertices. Therefore there are at most four exceptional
corners, and hence at most four non-strictly-convex faces.

### 3.2 The all-strictly-convex case

A strictly convex quadrilateral that is not a parallelogram has a
strip-admissible adjacent pair. To see this, suppose no adjacent pair were
strictly antipodal. Whenever a linear functional has a specified vertex as
its unique maximum, the opposite vertex must be its unique minimum.
The open normal cones at opposite vertices must therefore be negatives
of one another. Their boundary rays show that each pair of opposite edges
is parallel, making the quadrilateral a parallelogram.

If some face is not a parallelogram, use a cube symmetry to make its
admissible adjacent pair \(0,2\) on \(F_0\). The path

\[
F_2-5-F_1-3-F_4-0-F_0-2-F_3-7-F_5
\]

uses opposite pairs in every other internal face, so it supplies the
unfolding.

If all six faces are parallelograms, unfold \(F_0,F_2\) to opposite sides
of their common edge \(04\), retaining that edge as one two-face block
\(B\). This unfolding has no overlap. Put \(0\) at the planar origin and
write \(4=a\), \(2=b\), \(1=c\), so the two faces are the parallelograms
spanned by \((a,b)\) and \((a,c)\). The vectors \(b,c\) lie on opposite
sides of the line through \(a\).

Choose a linear functional \(\ell\) with
\(\ell(b)<0<\ell(c)\) and \(\ell(a)>0\): start with a functional
perpendicular to \(a\), with the required signs on \(b,c\), and perturb it
slightly. Then \(2=b\) is the unique minimum and \(5=a+c\) the unique
maximum of the whole block. It fits a strip with terminal vertices \(2,5\).
The block path

\[
F_4-3-F_1-5-B-2-F_3-7-F_5
\]

now unfolds all six faces. Its external hinge vertices avoid the retained
edge endpoints \(0,4\), so all connections are noncrossing.

### 3.3 At least one exceptional corner: a finite combinatorial lemma

Encode a corner assignment by \(t_0t_1\cdots t_5\), with \(t_i=0\) if
\(F_i\) is strictly convex, and \(t_i=j\in\{1,2,3,4\}\) if its \(j\)-th
listed vertex is reflex or flat. By Section 3.1, there are between one and
four nonzero entries, and their associated vertex labels are distinct.

The table below gives a strip path for every such assignment, modulo the
48 cube symmetries (permuting the three binary coordinates and flipping
any subset of their bits). The assignments are represented by the
lexicographically least word in each orbit. In a row with face word
\(f_0\cdots f_5\) and hinge word \(v_0\cdots v_4\), read the path as

\[
F_{f_0}-v_0-F_{f_1}-v_1-F_{f_2}-v_2-F_{f_3}-v_3-F_{f_4}-v_4-F_{f_5}.
\]

Every row is verified from the displayed face cycles: a strictly convex
internal face uses an opposite pair; an exceptional face uses vertices
other than its exceptional corner. The five hinge labels are distinct.

**Exhaustiveness of the finite table.** Corner assignments are matchings
between the six faces and eight vertices in the cube's 24-flag incidence
graph, of size \(1,\ldots,4\). A symmetry-fixed matching is a union of
orbits of flags, with no repeated face or vertex. The following small
Burnside table gives the number \(n_k\) of fixed size-\(k\) matchings.
A signed cycle \(+j\) or \(-j\) denotes a length-\(j\) coordinate cycle
with even or odd bit-flip parity respectively.

| Signed coordinate cycles | Number of symmetries | \(n_1\) | \(n_2\) | \(n_3\) | \(n_4\) |
| --- | ---: | ---: | ---: | ---: | ---: |
| \(+1,+1,+1\) | 1 | 24 | 216 | 912 | 1848 |
| \(-1,+1,+1\) | 3 | 0 | 4 | 0 | 0 |
| \(-1,-1,+1\) | 3 | 0 | 8 | 0 | 12 |
| \(-1,-1,-1\) | 1 | 0 | 12 | 0 | 36 |
| \(+2,+1\) | 6 | 4 | 8 | 16 | 18 |
| \(+2,-1\) | 6 | 0 | 12 | 0 | 38 |
| \(-2,+1\) | 6 | 0 | 0 | 0 | 4 |
| \(-2,-1\) | 6 | 0 | 0 | 0 | 4 |
| \(+3\) | 8 | 0 | 0 | 6 | 0 |
| \(-3\) | 8 | 0 | 0 | 0 | 0 |

These entries can be obtained directly by taking unions of flag orbits.
Here is an explicit arithmetic rule for checking every entry. For each
orbit \(\mathcal O\) of the 24 flags under the indicated symmetry, form
\[
1+t^{|\mathcal O|}
 \prod_{(f,v)\in\mathcal O}X_fY_v.
\]
Multiply these factors subject to \(X_f^2=Y_v^2=0\), then replace the
remaining \(X_f,Y_v\) by 1 and discard degrees above four. The coefficient
of \(t^k\) is the displayed \(n_k\): a surviving monomial is exactly a
union of flag orbits with no repeated face or vertex. All factors are
specified by the six displayed face cycles and the stated signed
coordinate permutation, so this is a finite arithmetic check.

For the identity, the counts can also be read without polynomial
notation. Clearly \(n_1=6\cdot4=24\), and
\(n_2=\binom62\,4^2-8\binom32=216\). A triple of faces either consists
of three orthogonal faces meeting at a vertex (eight choices), or
contains an opposite pair (twelve choices). Inclusion-exclusion on
coincident selected vertices gives respectively 42 and 48 assignments,
so \(n_3=8\cdot42+12\cdot48=912\).
Four faces either form two opposite pairs (three choices), or one
opposite pair and two further faces (twelve choices). The same count gives
\(256-128+8=136\) and \(256-160+32-8=120\), respectively. Hence
\(n_4=3\cdot136+12\cdot120=1848\).
The weighted column sums, divided by 48, are \(1,8,22,48\).
The table below has respectively \(1,8,22,48\) representatives with
one, two, three, four nonzero entries. The representatives are pairwise
inequivalent under the explicitly stated coordinate symmetries (each is
the least word in its orbit). Thus they exhaust all possibilities.

| Corner word | Face word | Hinge word |
| --- | --- | --- |
| 000001 | 152034 | 75063 |
| 000011 | 142035 | 31427 |
| 000012 | 052134 | 64172 |
| 000013 | 052134 | 64172 |
| 000101 | 134052 | 73065 |
| 000102 | 053124 | 46350 |
| 000103 | 053124 | 46350 |
| 000104 | 135042 | 37421 |
| 000111 | 143025 | 13605 |
| 000112 | 135042 | 37421 |
| 000113 | 143025 | 13605 |
| 000114 | 135042 | 37421 |
| 000121 | 042135 | 20536 |
| 000122 | 042135 | 20536 |
| 000123 | 042135 | 20536 |
| 000124 | 152034 | 75063 |
| 000130 | 042135 | 20536 |
| 000131 | 042135 | 20536 |
| 000132 | 042135 | 20536 |
| 000133 | 042135 | 20536 |
| 000134 | 135042 | 37421 |
| 001121 | 125043 | 15603 |
| 001122 | 340215 | 32417 |
| 001123 | 125043 | 15603 |
| 001124 | 251304 | 45360 |
| 001221 | 351204 | 67142 |
| 001223 | 043125 | 02714 |
| 001224 | 043125 | 02714 |
| 001324 | 251304 | 45360 |
| 001331 | 240315 | 10635 |
| 001332 | 034152 | 62174 |
| 001423 | 043125 | 02714 |
| 001432 | 043125 | 02714 |
| 001441 | 125043 | 15603 |
| 010101 | 134052 | 73065 |
| 010102 | 053124 | 46350 |
| 010103 | 053124 | 46350 |
| 010110 | 135042 | 37421 |
| 010111 | 152034 | 75063 |
| 010112 | 135042 | 37421 |
| 010113 | 041352 | 23764 |
| 010130 | 042135 | 20536 |
| 010131 | 042135 | 20536 |
| 010132 | 042135 | 20536 |
| 010133 | 042135 | 20536 |
| 010203 | 035142 | 26530 |
| 010204 | 153024 | 57241 |
| 010211 | 142035 | 31427 |
| 010212 | 142035 | 31427 |
| 010213 | 341205 | 23506 |
| 010214 | 142035 | 31427 |
| 010240 | 035142 | 26530 |
| 010241 | 035142 | 26530 |
| 010242 | 142035 | 31427 |
| 010243 | 035142 | 26530 |
| 010244 | 142035 | 31427 |
| 010304 | 152034 | 75063 |
| 010311 | 152034 | 75063 |
| 010312 | 315240 | 37412 |
| 010314 | 152034 | 75063 |
| 010331 | 042135 | 20536 |
| 010332 | 042135 | 20536 |
| 010334 | 240315 | 10635 |
| 010340 | 035142 | 26530 |
| 010341 | 035142 | 26530 |
| 010342 | 053124 | 46350 |
| 010344 | 152034 | 75063 |
| 010411 | 142035 | 31427 |
| 010412 | 135042 | 37421 |
| 010413 | 341205 | 23506 |
| 010432 | 135042 | 37421 |
| 010433 | 431502 | 23560 |
| 010442 | 142035 | 31427 |
| 011130 | 124053 | 51247 |
| 011330 | 240315 | 10635 |
| 011430 | 124053 | 51247 |
| 013031 | 153024 | 57241 |
| 013034 | 153024 | 57241 |
| 013044 | 142035 | 31427 |

All paths fit the strip criterion, completing the cube theorem.

## Current scope

These theorems close both seven-vertex, six-face types and the cube.
The remaining twice-truncated tetrahedron is covered by the complete
[support-model certificate](VERTEX_DOUBLE_TRUNCATION.md). Together with
the at-most-two-nontriangular-face theorem, these arguments cover every
six-face type. The [classification and conclusion](VERTEX_MINIMUM_FACES.md)
give the sharp face minimum \(F_{\min}=7\).

The arguments use explicit finite tables; exploratory programs are not
premises of the proof.
