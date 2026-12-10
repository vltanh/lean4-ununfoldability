# CF008: an explicit strip theorem and an octahedral refinement

Status: this proves a geometric subfamily, not universal CF008 unfoldability.
The complete six-vertex lower bound remains open. No Lean/build/CI is involved.

The [scalene extension](cf008-scalene-twisted-prism.md) removes the
equilateral-base assumption for arbitrary centered twists and proves a
more general angle criterion for congruent-base, equal-spoke metrics.
The present equilateral theorem additionally gives all 27 strip nets and
the prescribed-matching result below.

![A nonconvex twisted triangular prism and its proved strip unfolding.](../../figures/six_vertex_strip.svg)

## 1. Metric strip theorem

Write the octahedral faces as

\[
 B=b_0b_1b_2,\qquad U=u_0u_1u_2,
\]

and, with subscripts modulo three,

\[
 L_i=b_i b_{i+1}u_{i+1},\qquad
 R_i=b_i u_{i+1}u_i\qquad (i=0,1,2).
\]

In the census labels CF008 this is

\[
 (b_0,b_1,b_2)=(0,1,2),\qquad(u_0,u_1,u_2)=(4,3,5).
\]

Assume both base triangles have side length \(a>0\), all three
corresponding edges \(b_i u_i\) have one length \(p>0\), and all three
crossing edges \(b_i u_{i+1}\) have one length \(q>0\). Assume the
triangles of side lengths \((a,p,q)\) have positive area. Then this
entire metric sphere admits the following edge unfolding, regardless of
whether its given spatial realization is convex.

Put

\[
 s=\frac{q^2-p^2-a^2}{2a},\qquad
 H=\sqrt{p^2-s^2}>0.
\]

The strict triangle inequalities imply \(|p-q|<a<p+q\), equivalently
\(|s|<p\), so the square root is real and positive. Introduce planar
copies, where index three duplicates index zero,

\[
 \bar b_i=(ia,0),\qquad \bar u_i=(ia+s,H),
 \qquad i=0,1,2,3.
\]

Place the six lateral triangles at

\[
 \bar b_i\bar b_{i+1}\bar u_{i+1},\qquad
 \bar b_i\bar u_{i+1}\bar u_i,\qquad i=0,1,2.
\]

Every edge length is correct: horizontal edges have length \(a\),
corresponding edges have squared length \(s^2+H^2=p^2\), and diagonals
have squared length \((a+s)^2+H^2=q^2\). Each lateral pair therefore
fills one parallelogram. All three fill precisely

\[
 \{(x,y):0\le y\le H,\quad 0\le x-(s/H)y\le3a\}.
\]

Their interiors are disjoint: the \(i\)-th pair occupies the disjoint
strip \(ia<x-(s/H)y<(i+1)a\), and its diagonal divides the pair into
two triangles with disjoint interiors.

Attach \(B\) below \(\bar b_0\bar b_1\), using third vertex

\[
 (a/2,-\sqrt3a/2).
\]

Attach \(U\) above \(\bar u_2\bar u_3\), using third vertex

\[
 (s+5a/2,H+\sqrt3a/2).
\]

The interiors of these base triangles lie respectively in \(y<0\) and
\(y>H\), while every lateral interior lies in \(0<y<H\). This proves
all global nonoverlap, not only the angle conditions at the vertices.

Exactly seven original hinges remain: the three crossing edges
\(b_i u_{i+1}\), the two corresponding edges \(b_1u_1,b_2u_2\), and
the two base edges \(b_0b_1,u_2u_0\). The six lateral faces form a
path, with the two base faces attached as leaves. Thus the retained
hinges form a dual spanning tree. Equivalently, the five cut edges form
the Hamiltonian path

\[
 b_1-b_2-b_0-u_0-u_1-u_2.
\]

In the original CF008 labels the cut path is

\[
 \boxed{1-2-0-4-3-5}.
\]

All its consecutive pairs are original edges. This proves the theorem.
The result is an explicit zipper net: the same cut path works throughout
the entire stated metric family.

### Prescribed matching hinges

The construction has more freedom than the displayed zipper. One may
cut any one of the three corresponding edges as the seam, retain any
one base edge of `B`, and retain any one base edge of `U`. The six-triangle
band remains the same parallelogram strip, and the two bases remain
entirely in the opposite exterior half-planes. All 27 such trees unfold.

Consequently any prescribed **matching** of original edges can be kept
uncut. A matching contains at most one edge in each of the two triangular
bases. If it does not contain all three corresponding edges, choose a
corresponding edge outside the matching as the seam, and choose the base
hinges to include any specified base edges. Every crossing edge is
already retained. The only remaining case is the matching consisting of
all three corresponding edges. Relabel

\[
 b'_i=b_{-i},\qquad u'_i=u_{1-i}.
\]

This preserves the octahedral face set while interchanging the two
cross-edge length classes `p` and `q`. Apply the same strip construction
in the new labels: all old corresponding edges are now retained
crossing edges, and the seam belongs to the old crossing class.
Thus all cases are covered.

In particular, this metric family admits an unfolding keeping any one
specified edge, or any two specified disjoint edges, uncut. This is the
kind of retained-hinge strengthening needed by the polygon refinements
in Section 4, although their general metrics need not satisfy this
section's length equalities.

## 2. All centered regular twisted triangular prisms

Let \(R,z>0\), choose a twist \(\phi\), and set

\[
 b_i=(R\cos(2\pi i/3),R\sin(2\pi i/3),0),
\]

\[
 u_i=(R\cos(2\pi i/3+\phi),R\sin(2\pi i/3+\phi),z).
\]

Use the eight faces above. Whenever these faces are an eligible embedded
sphere, the preceding theorem applies, since

\[
 a=\sqrt3R,\quad
 p^2=z^2+2R^2(1-\cos\phi),\quad
 q^2=z^2+2R^2(1-\cos(\phi+2\pi/3)).
\]

Every lateral triangle has positive area because two of its distinct
vertices lie in one horizontal plane and the third lies in the other.
There is no restriction on \(z/R\), and no convexity hypothesis in the
unfolding theorem.

For clarity, the interval \(0<\phi\le\pi/6\) gives embedded,
nonconvex examples for every \(R,z>0\), which can be checked directly.
Here is a self-contained check. Identify the horizontal plane with the
complex plane, put \(\omega=e^{2\pi i/3}\), and intersect the lateral
surface with height \(\lambda z\), where \(0<\lambda<1\). Apart from
the common factor \(R\), its successive vertices are

\[
 A_i=\omega^i A,\quad D_i=\omega^i D,\qquad
 A=(1-\lambda)+\lambda e^{i\phi},\quad
 D=(1-\lambda)+\lambda e^{i(\phi+2\pi/3)}.
\]

Thus its cycle is \(A_0,D_0,A_1,D_1,A_2,D_2\). The determinants are

\[
 \det(A,D)=\sqrt3\lambda(1-\lambda)\cos(\phi+\pi/3)
                 +\frac{\sqrt3}{2}\lambda^2>0,
\]

\[
 \det(D,\omega A)=\frac{\sqrt3}{2}(1-\lambda)^2
             +\sqrt3\lambda(1-\lambda)\cos(\phi+\pi/3)>0.
\]

The cosine is nonnegative on the stated interval. Hence \(D_i\) lies
strictly inside the angular sector from \(A_i\) to \(A_{i+1}\), whose
angle is \(2\pi/3\). Each two-edge chain stays in that sector, and the
three sectors have disjoint interiors. The section is therefore a
simple polygon. These section arguments at every interior height, and
the two triangular bases at the endpoints, prove proper intersections
of the spatial faces and embeddedness of the sphere.

The section is nonconvex: writing
\(e=b_{i+1}-b_i\) in the horizontal plane gives

\[
 \det(A_{i+1}-A_i,D_i-A_i)
       =\lambda(1-\lambda)|e|^2\sin\phi>0
\]

(using actual, rather than radius-normalized, section coordinates). Thus \(D_i\) is on the
interior side of the chord \(A_iA_{i+1}\), and the turn at \(D_i\)
in the section cycle is strictly negative. A horizontal section of a
convex solid would be convex. These are therefore genuinely nonconvex
members of CF008, including the regular small-twist Schönhardt family.

This also explains why a proposed proof based on tetrahedralizing every
CF008 solid without additional vertices cannot cover the whole family:
Schönhardt's classical example forbids that step. The strip theorem
requires no solid tetrahedralization.

## 3. Open neighborhoods, not only exact symmetric metrics

For every fixed metric in Section 1, the same cut path continues to
unfold all sufficiently close eligible octahedral metrics.

Indeed, the displayed layout has no contacts between faces except
retained edges and the vertex contacts belonging to their consecutive
local fans. Every such fan has total angle at most \(4\pi/3<2\pi\):
the lateral band angle at an interior boundary vertex is \(\pi\), and
an attached equilateral base contributes \(\pi/3\); at the seam ends
the band angle is strictly smaller than \(\pi\). Consequently all
local angular gaps are positive. Outside sufficiently small disks about
the finitely many vertex copies, compact disjoint portions of
nonincident faces have positive separation. Coherent tree development
is continuous in positive triangle edge lengths. The angular gaps and
these finitely many positive separations persist under sufficiently
small changes. Near each retained edge, the two faces stay on opposite
sides by coherent development. This proves the assertion.

In particular, a strict nonconvex spatial member with
\(0<\phi<\pi/6\) has a full-dimensional open neighborhood of
six-vertex realizations covered by this one cut path. This statement
does not supply a quantified radius or cover all nonsymmetric metrics.

## 4. A second refinement relevant to the vertex minimum

CF004 has faces

`014, 0152, 0234, 235, 345, 145`.

Split `0152` along `12`, and split `0234` along `03`. The resulting
eight triangles are

`014, 012, 125, 023, 034, 235, 345, 145`.

Their graph is 4-regular on six vertices, with missing pairs
`05, 13, 24`. It is therefore the octahedral graph. One explicit map to
the CF008 labels of the census is

`old 0,1,2,3,4,5 -> new 0,1,2,4,3,5`.

It carries the displayed triangles exactly to
`013,012,125,024,034,245,345,135`, the CF008 face set.

When both diagonals give positive-area triangles, the same intact-face
argument as in stacked-six-vertex-reduction.md proves equivalence:
CF004 unfolds if and only if this octahedral refinement unfolds while
retaining both added diagonals. In census CF008 labels the required
retained original-coordinate diagonals `12,03` become `12,04`.
They are disjoint edges. This is distinct from the earlier stacked
refinement, which inserted `05,24` in the original labels.

CF006 likewise admits an octahedral refinement by splitting its
quadrilateral `0213` along `01`; the other diagonal `23` gave the
previous stacked refinement.

These are incidence reductions, not new universal closures. An
unrestricted CF008 unfolding theorem would still need a retained-hinge
extension to imply the polygon-faced CF004/CF006 conclusions. The
strip theorem above does satisfy those particular matching-hinge
requirements whenever its metric equalities hold, but those equalities
are not forced by the incidence or coplanarity conditions.

## Literature scope

The explicit general metric argument above is supplied in full; no
novelty claim is made for this familiar symmetric class. A standard
Schönhardt net is already widely illustrated, and the useful point here
is the uniform fixed-tree proof for all eligible values of the metric
parameters and its stability under arbitrary small perturbations.

Primary sources locating the broader context:

- E. Schönhardt, *Über die Zerlegung von Dreieckspolyedern in Tetraeder*,
  Math. Annalen 98 (1928), 309–312. Classical untetrahedralizable example.
- F. Hurtado, G. T. Toussaint, and J. Trias, *On Polyhedra Induced by
  Point Sets in Space*, CCCG 2003,
  https://www.cccg.ca/proceedings/2003/5.pdf , Section 3 discusses the
  Schönhardt construction and why its nonadjacent vertices are not
  internally visible.
- J. O'Rourke, *Unfolding Face-Neighborhood Convex Patches:
  Counterexamples and Positive Results*, CCCG 2013,
  https://www.science.smith.edu/~jorourke/Papers/PrismatoidsCCCG13Full12Jun13.pdf .
  Its prismatoid discussion assumes convexity; it does not close general
  nonconvex CF008.

No complete incidence family has been closed by this note.
