# Family-by-family global lower-bound programme

2026-12-10. This is a mathematical research ledger, not a claim of resolution.
The active census remains 46 incidence types, 15 universally unfoldable and 31
open. Every open label requires a proof for ALL its eligible realizations or an
explicit smaller obstruction. No Lean changes or compilation.

## 1. Queue and a structural simplification

Use the identifiers in the existing census, in increasing vertex count and
then increasing edge count. The first five cases settle the vertex lower
bound if all five can be closed; the remaining cases address the face bound.

| V,E,F | Open identifiers |
|---|---|
| 6,10,6 | CF004 |
| 6,11,7 | CF006, CF007 |
| 6,12,8 | CF008, CF009 |
| 7,11,6 | CF011 |
| 7,12,7 | CF013, CF014, CF015, CF016, CF017, CF018, CF019 |
| 8,12,6 | CF045 |
| 8,13,7 | CF046, CF048, CF049, CF050, CF051, CF052, CF053, CF054, CF055, CF056 |
| 9,14,7 | CF101, CF102, CF104, CF105, CF106 |
| 10,15,7 | CF181, CF185 |

**Lemma (reflex-edge localization, noncoplanar adjacent faces).**
Let H be the set of vertices of degree greater than three. If |H| <= 3 and
the graph induced by its complement is connected, then every reflex edge has
both endpoints in H.

Proof. At a trivalent vertex, noncoplanarity of adjacent faces and convexity
of the face corners imply that the three edge rays are linearly independent.
The three convex planar corner sectors form the boundary of a trihedral
cone. The interior of the solid is locally either that cone or its
complement, so all three incident dihedral angles have the same sign
(convex or reflex). Across an edge the sign is the same at both ends.
The convex hull of the surface has at least four extreme vertices, hence
one lies outside H. Its local trihedral solid must be the convex cone,
since the whole solid lies in a supporting halfspace there. Propagate its
convex sign through the connected trivalent induced graph. Every edge
incident to that graph is convex. This proves the assertion.

In particular, if H has at most two vertices, connectivity of the
trivalent induced graph follows from three-connectivity of the original
graph. If those vertices are nonadjacent, the solid is convex by the usual
local dihedral characterization of embedded convex-faced polyhedra.

Applied to the actual census edge lists, the lemma gives the following
nondegenerate reductions:

- 13 types forced convex: CF011, CF045, CF049, CF051, CF052, CF054,
  CF101, CF102, CF104, CF105, CF106, CF181, CF185.
- 9 types with at most one reflex edge: CF004, CF016, CF019, CF046,
  CF048, CF050, CF053, CF055, CF056.
- Two types whose possible reflex edges lie in a specified triangle:
  CF013 and CF017 (triangle 456).
- Seven other types: CF006, CF007, CF008, CF009, CF014, CF015, CF018.
  The lemma does not apply to these.

The already established zero/one-exception convexity theorem additionally
handles flat original cells for its hypotheses. The new two/three-exception
classification here assumes no coplanar adjacent faces; it is not a
perturbation theorem for flat cells. Convexity alone does not prove an edge
net. In particular, the convex cube remains a separate case.

## 2. CF004: exact parameter space for strictly convex quadrilaterals

Use A=4, B=5, U=0, V=2, P=1, Q=3. The faces are

    AUP, UPBV, UVQA, BVQ, ABQ, ABP.

The two quadrilaterals share UV. In a strict realization their planes are
distinct (otherwise all six vertices are coplanar), and the four points
A,B,U,V form a nondegenerate tetrahedron. Intersection of the two
diagonals in each strictly convex quadrilateral gives

    P = a U + b B - c V,   a,b,c > 0, a+b-c=1,
    Q = d V + e A - f U,   d,e,f > 0, d+e-f=1.

Conversely these inequalities, together with nondegeneracy of ABUV, give
an embedded strictly convex-faced sphere of the stated incidence.

To see the converse explicitly, project orthogonally perpendicular to AB
with A,B both projected to the origin. Let u,v denote the projections of
U,V; orient the plane so the angle from u to v is theta in (0,pi).
The projected P=a u-c v has argument strictly between theta-pi and 0;
Q=d v-f u has argument strictly between theta and pi. Hence the three
tetrahedra ABPU, ABUV, ABVQ occupy successive angular sectors about AB
with disjoint interiors and total angular span strictly less than
2pi. They meet precisely along the designated common triangles and AB.
The two coplanar pairs merge into the convex quadrilaterals UPBV and
UVQA: for instance the point (a U+b B)/(1+c)=(P+c V)/(1+c)
is in the interior of both diagonals UB and PV. Their union has the
claimed embedded boundary.

Up to similarity we can take A=(0,0,0), B=(1,0,0),
U=(x,r,0), V=(y,s,t), r,t>0. There are just nine real parameters:
x,r,y,s,t,a,c,d,f, with 0<a<1+c and 0<d<1+f.
The parameters b=1+c-a and e=1+f-d are determined.
No extra self-intersection condition is needed for this strict domain.

The only potentially reflex edge is AB. Its interior dihedral angle is
the total angular span from P to Q, in (0,2pi). The projected determinant
is

    det(p,q) = (a d - c f) det(u,v).

Consequently the solid is nonconvex exactly when a d < c f, with AB
flat when equality holds. All other edges are convex by the trivalent
sign argument (the tetrahedral core and strict quadrilaterals rule out
other coplanar adjacent planes), or by the following direct support
checks. The plane UBV has A and Q on the same side because the coefficient
of A in Q is positive; the plane UVA likewise has B and P on the same
side. For plane AUP, B and V have equal signed side because modulo that
plane b B=c V; Q is also on that side. The analogous calculation works
for BVQ. When ad>=cf, the angular ordering puts every vertex on the
inward side of both remaining face planes ABP and ABQ, proving convexity.
When ad<cf the reflex angle at AB rules it out.

This exact parameterization avoids sampling invalid embeddings. Flat
quadrilateral corners not covered by strict inequalities remain subject
to the earlier reduction in stacked-six-vertex-reduction.md.

## 3. A 36-tree first candidate family, and its exact support test

Partition the surface into two trivalent stars, one at P and one at Q:

    star P: UPBV, ABP, AUP
    star Q: UVQA, ABQ, BVQ.

Their common boundary is the four-edge cycle U-V-B-A-U.
Each star can be developed by cutting one of its three incident spokes.
The apex angle sum is at most 2pi by the spherical triangle inequality
for the three edge directions. Each convex face lies within its own
angular wedge at the apex; thus the three consecutive wedges give a
nonoverlapping patch for each cut. This proof applies to the quad as
well as the triangles.

There are 3*3*4=36 choices of two star cuts and one common retained
boundary edge. They are distinct dual spanning trees, out of 130 dual
spanning trees of CF004. If both stars admit a development supported by
the same boundary edge, glue along that edge in opposite halfplanes.
This is a sufficient global construction, NOT a necessary condition for
a tree to succeed.

An exact test needs no trigonometric approximation. Let O be the star
apex; write the three neighbors in cyclic order (a0,a1,a2) with the
quadrilateral between rays 0 and 1. Let w_i=a_i-O.
Let the extra quad vertex have vector k w_0+l w_1. For each start
i=0,1,2, develop four planar vectors X_0,...,X_3 (the cut ray appears
twice). Put X_0=(1,0), which scales every length by 1/|w_i|.
For each successive j,h in the cyclic order,

    X_next = ( (w_j dot w_h) X_current
               + sqrt(|w_j|^2 |w_h|^2-(w_j dot w_h)^2) J X_current )
             / |w_j|^2,

where J(x,y)=(-y,x). The extra vertex X_4 is k times the
copy of ray 0 plus l times the succeeding copy of ray 1; X_5=0.
The four boundary edges are ray0-extra, extra-ray1, ray1-ray2,
ray2-ray0, always taking copies in the corresponding face.
For an oriented boundary edge u->v, the entire patch is supported
if and only if every one of the six points z satisfies

    sign(det(v-u,-u)) det(v-u,z-u) >= 0.

Convexity reduces this to vertex inequalities. This yields an exact
semialgebraic test on the nine-dimensional parameter space. But the
proposed statement that a common supported edge ALWAYS exists is false.

## 4. Exact counterexample to the common-support shortcut

Here is a nonconvex, strictly convex-faced realization:

    A = (12680,-27430,28210)
    B = (-10360,4800,22970)
    U = (-90,230,80)
    V = (30,20,70)
    P = (-634360,292650,1397020)
    Q = (3837,-8236,8511)

It satisfies the parameter equations above with
(a,b,c)=(5,61,65), (d,e,f)=(4/5,3/10,1/10).
The core is nondegenerate (det(B-A,U-A,V-A) is nonzero by integer
arithmetic), and ad=4<13/2=cf, so the construction in Section 2
certifies all geometric hypotheses.

For P use rays (U,B,A), extra V=O+(5/65)w_0+(61/65)w_1.
For Q use rays (V,A,B), extra U=O+8w_0+3w_1.
The following table gives a witness z=X_j and a rational upper bound
m/10^9 on the signed determinant in Section 3, for each rejected
edge and each of its three possible fan cuts. The start is the index
of the first ray in the indicated ordered triple.

| Star | Start | Edge | j | m |
|---|---:|---|---:|---:|
| P | 0 | BA | 4 | -404108 |
| P | 0 | AU | 4 | -443456 |
| P | 1 | BA | 4 | -30986 |
| P | 1 | AU | 0 | -30613 |
| P | 2 | BA | 4 | -411617 |
| P | 2 | AU | 4 | -198 |
| Q | 0 | VU | 2 | -15924141 |
| Q | 0 | BV | 4 | -12926380 |
| Q | 1 | VU | 1 | -2953256 |
| Q | 1 | BV | 4 | -2953256 |
| Q | 2 | VU | 0 | -4245872 |
| Q | 2 | BV | 4 | -4245872 |

All bounds were checked using rational interval arithmetic, with the
square root of each positive integer D bounded between
floor(sqrt(D*10^60))/10^30 and (floor(sqrt(D*10^60))+1)/10^30.
Products use the minimum and maximum of the four endpoint products.
The sign of the apex determinant is strict in every row.
These instructions and the recurrence specify the checks independently
of any floating point optimizer.

Thus P cannot support BA or AU, while Q cannot support UV or VB.
No common supported edge is possible. This disproves the shortcut
even within the strictly nonconvex CF004 class.

## 5. The same example nevertheless has a rigorously certified net

Take start 0 for each patch, and join along UV, i.e. cut PU and QV
inside the respective stars. The retained edges in census notation are

    02, 14, 15, 34, 35.

To check cross-patch separation, transform the P development by a
similarity sending its boundary edge UV to (0,0)->(1,0). More explicitly,
if the developed directed edge is u->v, its normalized coordinates are

    z -> ( (z-u) dot (v-u), det(v-u,z-u) ) / |v-u|^2.

Use the same transform in the Q development for VU, followed by
(x,y)->(1-x,-y). Both transforms normalize length by the same physical
joining-edge length. Thus after a common rescaling the faces are rigid
copies, and the boundary segment is matched pointwise.

Both stars have face vertex lists in CCW order (5,0,4,1), (5,1,2),
(5,2,3), numbered 0,1,2. For each cross-patch face pair below,
a directed edge of the indicated P face separates the entire Q face
onto its exterior side. Shared edge endpoints are exactly (0,0) or
(1,0) and are handled by exact zero; the column m is a rational upper
bound on 10^9 times the maximum of the remaining vertex determinants.

| P face | Q face | P directed edge | m |
|---:|---:|---|---:|
| 0 | 0 | 0->4 | -36531576777 |
| 0 | 1 | 4->1 | -1937146603839 |
| 0 | 2 | 4->1 | -19977747617 |
| 1 | 0 | 1->2 | -16797982925034 |
| 1 | 1 | 1->2 | -12244986396889 |
| 1 | 2 | 1->2 | -12244986396889 |
| 2 | 0 | 5->2 | -664488443312816 |
| 2 | 1 | 5->2 | -349860085411622 |
| 2 | 2 | 5->2 | -349860085411622 |

The same rational square-root intervals and interval division by a
positive denominator certify these bounds. Every pair of cross-patch
faces therefore has disjoint interiors. The fan lemma handles pairs
within each patch. This is an actual exact edge unfolding of the
support-counterexample fixture, not a smaller ununfoldability witness.

## 6. Remaining CF004 task

A discovery run on 10,000 broad random strict realizations found a
common supporting edge in every sample; a subsequent wider-range
adversarial search found the exact failure above. Sampling is not a
coverage proof.

A more promising statement is that one of the 36 paired-star
developments succeeds using a separate separating axis for each
cross-patch face pair, rather than one common support line.
For any fixed paired development, the separating-axis theorem for
convex polygons gives a necessary and sufficient finite test.
If that 36-tree family is not sufficient, the full 130-tree family
must be used. The exact nine-parameter description provides the
domain for this universal inequality problem. We have not proved
the universal disjunction over either family. CF004 remains open.
The 31-family ledger therefore has not changed its closure counts.

No Lean files were changed and no Lean or CI was run.

## 7. Continuation: complete dent description and a fixed-hinge obstruction

The [convex-hull and parameter reduction](cf004-hull-and-parameter-reduction.md)
proves three additional facts:

- Replacing ABP and ABQ by APQ and BPQ exchanges the signs of convexity.
  Every strict nonconvex CF004 solid is its convex hull with the tetrahedral
  dent ABPQ removed. This geometric replacement does not preserve the two
  caps' intrinsic metrics.
- The entire `ad=cf` stratum unfolds: merge the coplanar triangles into
  the convex quadrilateral APBQ, apply the proved five-face theorem, and
  restore AB as an uncut hinge.
- Up to a symmetry and similarity, every remaining strict nonconvex case
  has `U=0,T=(1,0,0),P=(p,h,0),A=(x,y,z)`,
  `B=epsilon P+(1-epsilon)T`, `V=sT`, `Q=vT+eA`, where
  `h,z>0`, `epsilon,s` lie in `(0,1)`, `v,e>0`, and `v+e>1`.
  This is the whole domain, not a sampled subfamily. A virtual-tetrahedron
  argument also guarantees a supported AU or UV fan on one side, after
  the indicated relabeling.
- The weakly convex boundary reduces conditionally to the strict case:
  perturb the nonnegative affine coefficients to positive ones, choose a
  constant retained tree along a subsequence, and pass to its continuous
  development. Positive face areas and edge lengths persist, and an
  interior overlap in the limit would persist nearby. This does not mark
  the flat cases as unfolded before a strict universal theorem is proved.

The attempted restriction to the **nine paired-star trees retaining UV**
is now [exactly disproved](cf004-fixed-hinge-obstruction.md). The integer
fixture in that note makes both possible copies of triangle ABP overlap
the fixed opposite quadrilateral. Three small square-root intervals and
eleven positive determinant bounds prove failure of all nine trees.
A different original-edge net, joined along AU, is proved nonoverlapping
for that same fixture. The accompanying exact standard-library replay is
`scripts/edge/cf004_fixed_hinge_certificate.py`.

Section 7 of that note supplies a second exact counterexample with
`A=(10,0,1/100)`: even selecting the longer of AU and BV and allowing
**all nine** paired-star choices fails. Two rational points and fourteen
positive determinant bounds certify overlap for both possible copies of
ABP against the opposite quadrilateral. This refutes the full longer-edge
selector, including the earlier restriction to a fixed P-fan cut. It does
not make the example ununfoldable.

Consequently neither a fixed UV joining edge nor the stronger proposed
infinite-wedge avoidance lemma can complete the proof. The full 36-tree
paired-star family remains a possible sufficient family; its universal
coverage has not been proved. No claim about the 130-tree universal
disjunction or a smaller global obstruction follows.

**Current count remains 15 universally unfoldable active types and 31
open active types. CF004 is not closed.** No Lean changes or execution.

## 8. Proved CF004 regions and complete flat strata of two other types

The new [four-net theorem](cf004-obtuse-region.md) closes the strict domain

    b>1, e>1, angle UPB>=pi/2, angle VQA>=pi/2.

Both stars are restrictions of triangular mantles with obtuse root faces.
Each mantle supports its opposite root edge using one of two endpoint
cuts, so the two actual stars can be joined on opposite sides of UV.
This domain contains a nonempty open set of nonconvex CF004 realizations.

The independent [three-net theorem](cf004-trapezoid-subfamily.md) closes
all realizations

    U=0, P=(p,0,0), V=(v,w,0), B=(b,w,0),
    A=(x,y,z), Q=A+V,
    0<b-v<p<=b, w,z>0, x,y arbitrary.

It chooses explicit retained edges according to the signs of x and
wx+v*sqrt(y^2+z^2). The proof handles every face pair: a supported-fan
argument covers x<0; a corner-wedge separation handles the remaining
triangle when x>=0. This theorem also supplies a successful net for the
exact counterexample to the longer-edge selector. It is a proper
subfamily, not a parameterization of all CF004.

The [flat-stratum theorem](flat-six-face-strata.md) closes every CF011
or CF045 realization having a coplanar adjacent pair or a marked flat
corner. The flat-safe convexity theorem applies to both degree patterns.
Merging genuine facets leaves at most five facets, whose dome unfolding
lifts to a spanning tree on the intact original faces. Their remaining
strict six-facet realizations are still open.

| Incidence | New proved coverage | What remains |
|---|---|---|
| CF004 | Four-net obtuse-root region; complete displayed three-net subfamily | General strict nonconvex parameter domain, followed by the conditional flat limit |
| CF011 | Entire flat stratum | Six genuine facets with strict face corners |
| CF045 | Entire flat stratum | Six genuine facets with strict face corners |

These are genuine geometric subcase closures, but **no complete incidence
label is newly closed**. The active count is still 15 universally
unfoldable and 31 open. No Lean files, builds, or CI were run.


## 9. The three-net theorem extends beyond trapezoids

The [directional three-net theorem](cf004-directional-three-net.md) strictly
extends the preceding trapezoid result. Use

    U=0, P=(p,0,0), V=(v,w,0), B=(b,t,0),
    A=(x,y,z), Q=A+V,
    p,w,t,z>0, b>=p, 0<Delta=bw-tv<pw,
    v(b-v)>=w(t-w), (b-p)(b-v)+t(t-w)>=0.

The same three original-edge trees suffice, chosen by the signs of
A dot (B-V) and wx+v*sqrt(y^2+z^2). Both t>w and t<w are allowed.
The upward case uses containment in the V-corner cone. In the additional
downward subcase, F and G lie below the horizontal line through B,
whereas H lies above it; the V-star separates H from R.

The exact downward fixture p=3,v=5/2,w=2,b=4,t=1,A=(10,0,1)
shows why the additional argument is necessary: the developed F-copy
lies outside the V-corner cone, but the horizontal separation proves
nonoverlap. All hypotheses are polynomial inequalities except the
positive square root in the tree-selection rule.

This remains a restricted geometric theorem: S is a parallelogram, and
the stated direction bounds are required. General CF004 remains open,
and the total is still **15 closed incidence types and 31 open types**.

## 10. Vertex minimum: five exact real-algebraic instances

The [six-vertex reduction](six-vertex-real-algebraic.md) isolates the five cases CF004/006/007/008/009, with 1,283 original cut trees and 1,568 shared dual-path overlap predicates. It gives an exact existential polynomial encoding of a smaller obstruction, including proper spatial intersections and flat corners. All five preliminary Z3 instances returned unknown (timeout); no universal closure is claimed. The vertex minimum remains between six and seven. No Lean changes.

## 11. Complete CF007 parameter domain and new positive geometric regions

The latest mathematical continuation supplies the following coverage.

| Incidence | Proved result | Remaining universal obligation |
| --- | --- | --- |
| CF007 | Every nonflat metric has a representative in the explicit ten-parameter domain; the weak quadrilateral boundary follows conditionally from a strict-case theorem | Prove a successful tree exists throughout that strict domain |
| CF007 | The prescribed tree `{03,04,12,14,23,34}` unfolds a full-dimensional nonconvex region, with a larger exact radical support criterion | The support inequalities are not automatic in the full domain |
| CF008 | All embedded centered twists of arbitrary scalene triangular prisms unfold, at every positive height; three specified double-star cut trees work | Arbitrary noncongruent bases and unequal spokes are not covered |
| CF008 | Congruent-base, equal-spoke metrics unfold when at most one corresponding vertex pair contains a negative-curvature vertex | The metric equalities and curvature hypotheses are substantive |
| CF008, with conditional application to refinements of CF004/CF006 | The equilateral strip theorem gives 27 successful trees and can retain any prescribed edge matching | A refined metric must satisfy the strip theorem's metric equalities; inserted diagonals must be positive-area and remain uncut |

Full proofs:

- [Complete CF007 domain and weak-boundary reduction](cf007-complete-coordinate-domain.md).
- [Supported-petal region, explicit fixed net, and strict nonconvex example](cf007-supported-petal-region.md).
- [Scalene twisted-prism theorem and intrinsic curvature criterion](cf008-scalene-twisted-prism.md).
- [Equilateral strip, prescribed matching, and octahedral refinement identities](cf008-parallelogram-strip.md).

The [algebraic encoding](six-vertex-real-algebraic.md) also has an audited
compact mode. Positive face scaling reduces the independent local-frame
variables to eight per map. A proved three-face fan lemma removes 33
identically nonoverlapping path predicates, leaving **1,535 predicates**;
all **1,283 tree clauses remain**. The independent 100-digit development
and polygon-clipping regression check passes for five ordinary and three
flat-corner fixtures. The unoptimized output is preserved byte for byte.
These checks validate the implementation on stated fixtures, not the
universal geometric assertion; no SAT or UNSAT certificate is claimed.

**All five complete six-vertex incidence families remain open.** The
current global bounds and the count of **15 closed / 31 open** active
types are unchanged. The new positive arguments are pen-and-paper proofs;
no Lean files, builds, or CI were run in this continuation.

## 12. Entire nonnegative-curvature strata of three six-vertex types

Write `kappa(v)=2*pi-sum_f angle_f(v)`. The
[universal-vertex star theorem](nonnegative-universal-vertex.md) and the
[octahedral surgery theorem](cf008-nonnegative-curvature.md) give the
following general statements. In every row **all original vertex
curvatures are assumed nonnegative**; the given solid may be nonconvex.

| Incidence | Proved coverage | Original-edge construction |
| --- | --- | --- |
| CF007 | Entire nonnegative-curvature stratum | Cut the five spokes from vertex 5 |
| CF009 | Entire nonnegative-curvature stratum | Cut the five spokes from vertex 4 or from vertex 5; both choices work |
| CF008 | Entire nonnegative-curvature stratum | Select a maximum-curvature vertex B, take its opposite A, cut all four A-spokes and one B-spoke; one of 24 specified trees works |
| CF004 | `kappa(0)>=pi/2` or `kappa(2)>=pi/2`, with a sharper face-angle version | Replace a star's quadrilateral diagonal cut by an original boundary edge |
| CF006 | `kappa(2)>=pi/2`, `kappa(3)>=pi/2`, `kappa(0)>=2*pi/3`, or `kappa(1)>=2*pi/3` | The diagonal surgery or its degree-three-target extension |

The octahedral proof supplies a global separation argument. Every
opposite-vertex shortest path crosses just one equatorial edge, so the
last star cut splits only two original triangles. The two triangular end
pieces have angles summing to less than `pi` at B. One has angle less
than `pi/2`, while the maximum vertex curvature is at least `2*pi/3`.
The classical star-unfolding theorem supplies an empty angular region
of that curvature containing no part of the net. Moving the smaller piece
there and regluing the temporary seams restores both original triangles.
All cuts in the final net are original edges.

The sources, marked flat vertices, and doubly covered convex metric
carriers are handled explicitly in the proofs. The conclusion does not
assert that the original spatial solid is convex or that its edges become
edges of Alexandrov's convex realization. The proof uses intrinsic
shortest paths and preserves the prescribed original faces at the end.

Consequently, an obstruction in **CF007, CF008, or CF009 must have a
negative-curvature vertex**. An uncovered CF006 realization with all
curvatures nonnegative must have `kappa(0),kappa(1)<2*pi/3` and
`kappa(2),kappa(3)<pi/2`; hence `kappa(4)+kappa(5)>5*pi/3`.
These remaining regions are not closed. No entire incidence label is
removed from the open census, and `6 <= V_min <= 7` remains the proved
global interval.
