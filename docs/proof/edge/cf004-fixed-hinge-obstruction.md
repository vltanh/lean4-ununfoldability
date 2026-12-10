# CF004: fixed-hinge and longer-edge selectors can fail

This note gives complete pen-and-paper counterexamples to two proposed
**nine-tree selectors**. Both displayed polyhedra have other successful
edge unfoldings. The first has the certified AU net in Section 5; the
second is covered by the [three-net subfamily theorem](cf004-trapezoid-subfamily.md).
Neither counterexample closes the full CF004 incidence family.

No Lean is used. The small rational computations below can be replayed with
`python scripts/edge/cf004_fixed_hinge_certificate.py`.

## 1. Integer realization

Use the names and faces from the
[CF004 parameterization](family-by-family.md#2-cf004-exact-parameter-space-for-strictly-convex-quadrilaterals):

| Vertex | Coordinates |
|---|---|
| U | (0,0,0) |
| V | (50,0,0) |
| P | (500,10,0) |
| B | (140,1,0) |
| A | (600,-10,5) |
| Q | (1250,-20,10) |

The six original faces are

    F=AUP, R=UPBV, S=UVQA, H=BVQ, I=ABQ, G=ABP.

Here

    P=9U+10B-18V,       Q=V+2A-2U,
    det(B-A,U-A,V-A)=-250.

All six affine coefficients are positive, both coefficient sums are one,
and the core tetrahedron is nondegenerate. The parameterization theorem
therefore proves embeddedness, strict convexity of the two quadrilaterals,
nondegeneracy of the four triangles, and the stated original incidence.
Moreover `ad-cf=9-36=-27<0`: AB is the unique reflex edge.

## 2. Precisely which nine trees are excluded

Join the two quadrilaterals R and S along UV. At P retain two of
`PU,PB,PA`; at Q retain two of `QV,QA,QB`. These are nine distinct dual
spanning trees, each made from two three-face fans and their common UV
hinge.

Develop R and S in opposite halfplanes of UV. Same-side placement would
already overlap near the interior of UV. Up to a common planar isometry,
their vertices are

    U=(0,0), V=(50,0), P=(500,10), B=(140,1),
    A=(600,-5 sqrt(5)), Q=(1250,-10 sqrt(5)).

Write `S=[U,A,Q,V]` in counterclockwise order.

The triangle G=ABP has only two possible copies in these three P-fan
choices:

- **G1:** directly attached to R along PB. This occurs when PA or PU is
  cut.
- **G0:** attached along PA to F, with F directly attached to R along PU.
  This occurs when PB is cut.

We prove that **both G0 and G1 overlap the fixed quadrilateral S**.
The choice of Q-fan cut cannot affect this overlap, so all nine trees fail.

## 3. The directly attached triangle overlaps

Put `r=sqrt(5)`, `s=sqrt(34001)`, `t=sqrt(50901)`.
In the G1 development the copy of A is

    A1=((959700+5s)/1601, (19990-200s)/1601).

This follows directly from rigid triangle development along PB. Indeed,

    |B-P|^2=129681,
    (A-P) dot (B-P)=-35820,
    |(B-P) cross (A-P)|=45s.

For a counterclockwise polygon, a point is strictly inside precisely when
all directed-edge determinants are positive. The four determinants for
A1 against the ordered boundary `[U,A,Q,V]` have the following **integer
lower bounds**:

| Directed edge | Lower bound |
|---|---:|
| U to A | 378 |
| A to Q | 410 |
| Q to V | 348 |
| V to U | 527 |

Thus A1 lies strictly inside S. Since G1 is a nondegenerate triangle,
interior points of G1 occur arbitrarily close to A1. A sufficiently small
open disk around A1 is contained in S, proving an actual interior overlap.

## 4. The other triangle copy also overlaps

The directly attached copy of F has its A vertex at

    A0=((1499500-5t)/2501, (29990+250t)/2501).

For verification, `|P-U|^2=250100`,
`(P-U) dot (A-U)=299900`, and
`|(P-U) cross (A-U)|=50t`.

Let `D=A0-P`, and let `J(x,y)=(-y,x)`. Attaching G to F across PA puts
its B vertex at

    B0=P-(2388/695)D-(3s/695)JD.

The coefficients use

    |A-P|^2=10425,
    (B-P) dot (A-P)=-35820,
    |(A-P) cross (B-P)|=45s.

Consequently `G0=[P,B0,A0]` is counterclockwise. The rational point

    Z=(480,-17/2)

is strictly inside both S and G0. The determinant lower bounds are:

| Polygon | Directed edge | Lower bound |
|---|---|---:|
| S | U to A | 266 |
| S | A to Q | 399 |
| S | Q to V | 573 |
| S | V to U | 425 |
| G0 | P to B0 | 2674 |
| G0 | B0 to A0 | 4280 |
| G0 | A0 to P | 1342 |

All eleven lower bounds in Sections 3 and 4 follow from just three
rational square-root enclosures:

    2236/1000 < sqrt(5) < 2237/1000,
    184393/1000 < sqrt(34001) < 184394/1000,
    225612/1000 < sqrt(50901) < 225613/1000.

Squaring the positive endpoints verifies these intervals by integer
arithmetic. Substitute intervals into the displayed formulas; for each
product use the smallest and largest of its four endpoint products.
The listed integers are floors of the resulting lower bounds. They are
all positive. No numerical angle evaluation or optimization is needed.
This completes the proof that all nine UV paired-star trees overlap.

## 5. An explicit successful original-edge net

The same polyhedron unfolds by retaining

    AU, PU, PA, QV, QB.

In the census labels `(U,P,V,Q,A,B)=(0,1,2,3,4,5)`, these are

    04, 01, 14, 23, 35.

Cut PB in the P-star and QA in the Q-star, and join the resulting fans
along AU. Both fans are supported by that boundary segment. Here is a
short exact support certificate using the recurrence already proved in
the [family ledger](family-by-family.md#3-a-36-tree-first-candidate-family-and-its-exact-support-test).

For P use the ordered neighbor rays `(U,B,A)`, start 1, and quad
coefficients `9/18,10/18`. Its six points are indexed as in that recurrence;
its A-to-U edge is `X1 to X2`. For Q use ordered rays `(V,A,B)`, start 1,
and coefficients `1/2,1`; its U-to-A edge is `X4 to X3`.

For each nonendpoint vertex, the directed-edge determinant has the
following positive rational lower bound `m/10^9`:

| Fan | Vertex indices, in order | Numerators m, in the same order |
|---|---|---|
| P | 0,3,4,5 | 755517239,32672260,13318617,86987492 |
| Q | 0,1,2,5 | 6972754,5028266,1322725,1322725 |

Every square root in this recurrence is the square root of an explicit
positive integer D. To replay these bounds, put
`k=floor(sqrt(D*10^60))` and enclose the root between `k/10^30` and
`(k+1)/10^30`. Check `k^2 <= D*10^60 < (k+1)^2` by integer arithmetic.
All remaining operations are rational interval operations.

The three face wedges of each fan have total angle at most one full turn,
so each fan is internally nonoverlapping. Its faces are convex, hence the
vertex determinant tests put its entire image in the indicated closed
halfplane. Undo the two fan normalizations by multiplying the P fan by |PB| and
the Q fan by |QA|; this preserves all support signs. Align the two copies
of AU with opposite boundary directions; then the fans occupy opposite
halfplanes. Their AU lengths now agree because they come from the same
original segment. Thus all six original
face interiors are pairwise disjoint and the retained dual graph is a tree.

## 6. Consequence for the research programme

The sufficient condition “one of the nine UV paired-star trees works” is
false, even for a strict embedded CF004 realization with just one reflex
edge. Its proposed four-tree subfamily is therefore also insufficient.
The infinite-wedge avoidance lemma used to motivate that subfamily is not
available either: this example's two joined P-patch placements both enter
the opposite root quadrilateral, hence also its corner wedge.

The full 36-tree paired-star family, the full 130-tree family, and universal
CF004 edge unfoldability remain unresolved. No universal census closure
follows from this counterexample.

## 7. The longer mixed edge does not suffice

The conjecture that one can always join the two CF004 stars along the longer of AU and BV, and then choose one of its nine paired-star nets, is false. This is an exact counterexample to that selector, not to edge unfoldability of CF004.

Take U=(0,0,0), P=(20,0,0), B=(30,1,0), A=(10,0,1/100), V=(28,1,0), Q=(38,1,1/100).

Then P=U+10B-10V and Q=V+A-U. Thus the strict parameterization has coefficients (a,b,c)=(1,10,10), (d,e,f)=(1,1,1), and ad-cf=-9<0. The core determinant det(B-A,U-A,V-A)=1/50 is nonzero. The strict parameterization therefore proves this is an eligible embedded strictly convex-faced CF004 sphere. Its mixed edge lengths satisfy |AU|^2=1000001/10000 > 4=|BV|^2.

Write F=AUP, R=UPBV, S=UVQA, G=ABP. Root F and join S to it along AU. In a coherent planar frame U=(0,0), P=(20,0), A=(10,1/100).

Let s=sqrt(1000101), t=sqrt(1000785). The developed S has

V_S=((28000000-t)/1000001,(28000+1000t)/1000001), Q_S=A+V_S.

Indeed |UA|^2=1000001/10000, A dot V=280, and |A cross V|=t/100. The positive perpendicular term in the hinge formula places S opposite F across AU. Its counterclockwise vertex order is [U,A,Q_S,V_S].

If PA is cut in the P-star, R is attached to F across PU, putting B_R=(30,-1). G attaches to R across PB, giving

A_R=((102000+s)/10100,(1000+s)/1010).

Here |PB|^2=101, (B-P) dot (A-P)=-100, and |(B-P) cross (A-P)|=s/100. The positive perpendicular term puts G opposite R across PB. Its counterclockwise order is [P,B_R,A_R].

For either other P-star cut, PA is retained. G attaches directly to F across PA, giving

B_D=((30000020+s)/1000001,(-10000+1000s)/1000001).

The negative perpendicular term on the directed hinge P to A puts G opposite F. The counterclockwise order is [P,B_D,A]. These exhaust all three P-star choices. The Q-star choice affects neither S nor G.

Set Z_D=(12,1/10), Z_R=(19,1/2). The following rational lower bounds for directed-edge determinants have denominator 1000:

| Point and polygon | Lower bounds |
| --- | --- |
| Z_D in [U,A,Q_S,V_S] | 880, 463, 9123, 9540 |
| Z_D in [P,B_D,A] | 8920, 159, 920 |
| Z_R in [U,A,Q_S,V_S] | 4810, 4463, 5193, 5539 |
| Z_R in [P,B_R,A_R] | 4000, 3079, 2920 |

All entries are positive. They follow by rational interval substitution using 1000050/1000<s<1000051/1000 and 1000392/1000<t<1000393/1000, whose enclosures follow by squaring positive endpoints. Hence Z_D is strictly inside S and the direct G-copy, while Z_R is strictly inside S and the remote G-copy. All nine AU-joined paired-star nets fail despite AU being the longer mixed edge.

The construction comes from fixing U,P,B,V and letting A=(10,0,h), Q=V+A, h>0 tend to zero. All strict realization conditions persist. The direct G-copy overlaps S near A as A approaches segment UP; the copy through PB crosses S farther away. The two strict witnesses show that h=1/100 already realizes both overlaps.

The [three-net theorem](cf004-trapezoid-subfamily.md) supplies a successful
original-edge unfolding of this second example by retaining
`PU,PA,UV,QV,QA`. Thus the failed longer-edge rule cannot be mistaken for
an ununfoldability certificate.
