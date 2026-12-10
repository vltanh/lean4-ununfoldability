# CF004: exact convex-hull flip and the planar-side stratum

This is a rigorous structural reduction. It does not prove that every CF004
realization edge-unfolds.

Use the strict parameterization

P=aU+bB-cV, Q=dV+eA-fU,
a,b,c,d,e,f>0, a+b-c=d+e-f=1,

where A,B,U,V are affinely independent. The original faces are
AUP, UPBV, UVQA, BVQ, ABQ, ABP. Put D=ad-cf.

## Complementary surface

Replace ABP,ABQ by APQ,BPQ, leaving the four other original faces fixed.
This replacement is another strict CF004 surface. To see this, relabel

(A',B',U',V',P',Q')=(P,Q,U,V,A,B).

Its positive coefficients are

(a',b',c')=(f/e,1/e,d/e),
(d',e',f')=(c/b,1/b,a/b).

The affine normalization identities hold, and its tetrahedral core PQUV
is nondegenerate: its determinant has magnitude be times that of ABUV.
Thus the exact strict-domain realization theorem applies. Moreover

D'=(cf-ad)/(be)=-D/(be).

Consequently exactly one of the two complementary surfaces is convex
when D is nonzero. The convex one is the convex hull of the same six points.
In particular, when D<0, the original solid is the convex hull with a
single tetrahedral dent ABPQ.

Here is a direct support-plane check, independent of the geometric
convexity classification. For this calculation only, take affine
coordinates A=0, B=(1,0,0), U=(0,1,0), V=(0,0,1). Then
P=(b,a,-c), Q=(0,-f,d). Affine coordinates preserve supporting halfspaces;
no claim is made that they preserve unfolding metrics.

* UVQA lies in x=0, with B,P strictly on the x>0 side.
* UPBV lies in x+y+z=1, with A,Q strictly on the x+y+z<1 side.
* AUP lies in c x+b z=0, with B,V,Q giving the positive values c,b,bd.
* BVQ lies in f x+(d-1)y+f z-f=0, with A,U,P giving -f,-e,-ae.
* APQ lies in D x-bd y-bf z=0, with B,U,V giving D,-bd,-bf.
* BPQ has a defining affine functional whose values at A,U,V are
  -D,ce,ae. (Use normal (P-B) cross (Q-B).)

When D<0 these are six supporting facets, and their listed incidence
forms the complementary CF004 sphere, proving the hull assertion.
The two original triangles ABP,ABQ instead bound the inward tetrahedral
notch. Equivalently the outward-oriented boundary of the original solid
plus the outward boundary of tetrahedron ABPQ cancels these two triangles
and equals the boundary of the convex hull. The crossing-number argument
already used for the three-tetrahedron decomposition implies interior
multiplicity one and hence no overlap between the solid and the added
tetrahedron.

For reference, when D<0 and v=volume(ABUV),

volume(original)=(1+c+f)v,
volume(hull)=((1+c)(1+f)-ad)v,
volume(dent)=(cf-ad)v.

The first identity follows from the three constituent tetrahedra; the
second follows either from the complementary parameterization or the
last identity.

## Exact closure of D=0

If D=0, then

dP+cQ=bdB+ceA.

The sums of coefficients on both sides agree:
d+c=bd+ce. All four coefficients are positive. Therefore the diagonal
segments PQ and AB meet at an interior point of each. The four points
are coplanar, since D=0, and no three are collinear: P,Q lie on opposite
sides of AB, while the positive diagonal intersection places A,B on
opposite sides of PQ. Thus APBQ is a strict convex quadrilateral, and
ABP union ABQ is exactly this quadrilateral.

After merging these two faces the surface has five faces:

AUP, UPBV, UVQA, BVQ, APBQ.

It has triangular-prism incidence and is convex by the already proved
[five-face convex-faced theorem](five-face-convex-lower-bound.md). That theorem supplies an edge unfolding.
Restore the original diagonal AB as an uncut hinge in its quadrilateral
face; this is an unfolding of the original six intact CF004 faces.

This is an elementary pen-and-paper closure of the entire D=0 stratum.
For D>0 the original surface is convex and the cited convex <=6-vertex
theorem applies. The remaining strict CF004 target is exactly D<0.

## Why the hull flip is not yet an unfolding transfer

The two replacing triangular caps do not have the same intrinsic metric.
If the four unchanged faces are fixed in the plane, the dent cap can in
general be attached along at most one boundary edge without imposing extra
closure equations. The flat development of ABP+ABQ is not generally
contained in the flat development of APQ+BPQ. Thus existence of a net of
the convex hull does not by itself provide a net of the dented surface.
A cap replacement theorem needs a proved clearance or separation condition.

## A simpler complete domain for the remaining nonconvex case

The nine parameters in the original description can be replaced by nine
parameters with independent, elementary inequalities. This covers **every**
strict nonconvex CF004 realization, up to similarity and a symmetry of the
incidence map; it is not a restriction to a special coordinate family.

First, D<0 implies b>1 or e>1. Indeed, if b<=1 and e<=1, then
c=a+b-1<=a and f=d+e-1<=d, contradicting ad<cf. The incidence symmetry

    (A,B,U,V,P,Q) -> (B,A,V,U,Q,P)

interchanges b and e. Hence assume b>1. Define

    T=U+[c/(b-1)](V-U).

Since c-(b-1)=a>0, T lies beyond V on the ray UV. The parameter equation
for P gives

    B=(1/b)P+(1-1/b)T.

Thus B is strictly between P and T. Normalize by a Euclidean similarity:

    U=(0,0,0), T=(1,0,0), P=(p,h,0), A=(x,y,z),
    B=epsilon P+(1-epsilon)T,
    V=s T,
    Q=v T+e A.

The full domain is precisely

    p,x,y real; h,z>0;
    0<epsilon<1; 0<s<1;
    v,e>0; v+e>1.

If a product domain is preferable, set
`v=(1+g)rho`, `e=(1+g)(1-rho)`, with `g>0` and `0<rho<1`.
The domain then consists of three unrestricted real parameters `p,x,y`,
three positive parameters `h,z,g`, and three parameters
`epsilon,s,rho` strictly between zero and one.

The sign of z may be made positive by reflection. The transformations
are similarities and reflections, so they preserve all face metrics and
successful original-edge layouts.

To verify both directions, recover

    b=1/epsilon,
    c=(b-1)/s,
    a=c(1-s),
    d=v/s,
    f=v/s+e-1.

These are positive: for f use v/s+e-1>v+e-1>0. Their two normalization
identities hold, the core is nondegenerate because h,z>0, and

    D=ad-cf=c(1-v-e)<0.

Conversely the preceding construction from an arbitrary strict nonconvex
realization produces exactly these coefficients and inequalities. There
is no additional embeddedness constraint. Embeddedness follows from the
already proved strict-domain realization theorem.

This gives a complete geometric interpretation: B lies on PT, V lies on
UT, and Q lies in the plane AUT beyond the line AT, on the side opposite
U. The last assertion is exactly v+e>1.

## A support lemma inherited from a tetrahedron

Assume b>1, and use T above. Consider the triangular mantle at P with
base triangle UTA:

    PUT, PTA, PAU.

The original P-star, with faces UPBV, PBA, PAU, is a facewise subset:

    UPBV subset PUT,
    PBA subset PTA,
    PAU unchanged.

Indeed, V is on UT and B is on PT. This inclusion is preserved by each
of the three fan developments. The ray PB equals the ray PT, so a cut at
PB corresponds to a cut at PT; the other two possible cuts are unchanged.

The proved [triangular-mantle two-edge support lemma](triangular-bipyramid-unfolding.md#2-at-least-two-base-edges-admit-supporting-fans)
says at least two of AU, UT, AT support a mantle fan. In particular at
least one of AU or UT supports some such fan. Subsets preserve support,
and UT has the same line as UV. Therefore:

> If b>1, the P-star admits a fan supported by AU or by UV.

The symmetric statement is:

> If e>1, the Q-star admits a fan supported by BV or by UV.

Since D<0 implies b>1 or e>1, at least one of these two conclusions always
applies. Neither conclusion says that both stars support the same edge.
The earlier exact common-support counterexample prevents using this
one-sided lemma as a complete unfolding proof.

## Extending a strict theorem to flat quadrilateral corners

This section is a **conditional reduction**, not a claim that all flat
realizations already unfold.

The four degenerate-diagonal cases listed in the
[prior merger argument](stacked-six-vertex-reduction.md#flat-quadrilateral-corners)
already unfold. For the other weakly convex quadrilaterals, that argument
gives a nondegenerate core ABUV and coefficients

    a,b,d,e >= 0, c,f > 0,
    a+b=1+c, d+e=1+f.

It establishes outward attachment and star-shapedness, not an unfolding.
For example, `a=0,b=2,c=1,d=e=f=1` has a flat corner at B in UPBV;
it is not one of the four merged cases.

**Proposition.** If every strictly convex-quadrilateral CF004 realization
has an edge unfolding, then every eligible CF004 realization has an edge
unfolding under the convention permitting boundary contact.

**Proof.** In a remaining weak realization keep A,B,U,V,c,f fixed. For
`0<delta<1`, replace

    (a,b) by (1-delta)(a,b)+delta((1+c)/2,(1+c)/2),
    (d,e) by (1-delta)(d,e)+delta((1+f)/2,(1+f)/2).

The new coefficients are strictly positive and preserve their two affine
normalizations. The strict-domain realization theorem gives an embedded
strictly convex-faced CF004 sphere for every delta. Its six vertices and
face polygons converge to the prescribed weak realization as delta tends
to zero. All its original edges and face areas have positive limits.

Under the proposition's hypothesis, choose a nonoverlapping net for each
member of a sequence with delta tending to zero. If a net retains more
hinges than a tree, choose a spanning tree of its connected retained dual
graph, without moving any face. There are only finitely many original
dual spanning trees. Pass to a subsequence using a fixed tree.

Normalize a root face in the plane. Its rigid placement may be chosen
continuously: choose an edge and a third vertex not on that edge in the
limiting positive-area face. Along each tree hinge, choose a vertex of
the child face not on the hinge line in the limit. The edge direction
and its in-plane perpendicular then form a continuous orthonormal frame
for all sufficiently small delta. Match the hinge and place the child
in the opposite halfplane from its parent. Recursing along the finite
tree produces continuous planar placements, including at delta=0.

These are the chosen nonoverlapping developments after normalization:
two nondegenerate convex polygons on the same side of a shared edge
overlap near its relative interior, so a nonoverlapping net must make
the opposite-side choice at every retained hinge. This determines each
child uniquely once its parent is fixed.

No two limiting face interiors intersect. Otherwise a point in their
common interior has strictly positive directed-edge determinants for
all edges of each of the two limiting convex polygons. The edges have
positive lengths, including those adjacent to a flat corner. Continuity
and finiteness keep all these determinants positive for sufficiently
small delta, contradicting nonoverlap of the approximating nets.
The limiting hinges retain their positive original lengths, so the
limiting layout is edge-connected. Every face remains an intact isometric
copy. Boundary contacts cause no difficulty under the stated convention.
This proves the proposition. QED.

Thus the flat cases need no separate universal theorem **once** the strict
case is proved. They must not be recorded as unconditionally closed now.

## Status after these reductions

For strict quadrilaterals, D=0 is closed above and D>0 is covered by the
cited convex six-vertex theorem. The displayed product domain is the
entire strict nonconvex CF004 problem. The conditional limiting proposition
shows that closing this domain would close the remaining flat cases too.

Even in this domain the nine paired-star trees retaining UV are
[not sufficient](cf004-fixed-hinge-obstruction.md). The available joining
cycle is UV, VB, BA, AU. Choosing among these four edges, or using the
remaining original dual trees, still requires a universal global separation proof.
CF004 remains open; no whole-family census count changes here.
