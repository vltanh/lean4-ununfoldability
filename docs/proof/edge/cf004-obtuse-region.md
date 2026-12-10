# CF004: an open region covered by four nets

This pen-and-paper theorem closes a nonempty open portion of the strict
nonconvex parameter space, not the entire CF004 incidence family. Its
proof uses the [triangular-mantle support tests](triangular-bipyramid-unfolding.md#lemma-1-two-support-tests)
and the [virtual-tetrahedron reduction](cf004-hull-and-parameter-reduction.md#a-support-lemma-inherited-from-a-tetrahedron).
No Lean or numerical search is involved.

## Lemma

Let `XAB, XBC, XCA` be a triangular mantle with positive-area faces.
If `gamma = angle BXC >= pi/2`, then the base edge `BC` supports a fan
obtained by cutting one of the two endpoint spokes `XB, XC`.

**Proof.** Use the corner totals `x_A,x_B,x_C` and half apex sum `s`
from the triangular-mantle support lemma. The angle triangle inequality
gives `gamma <= angle AXB + angle CXA`, hence `s >= gamma >= pi/2`.
The identity `x_A+x_B+x_C+2s=3pi`, with `x_A>0`, gives
`x_B+x_C<2pi`; thus at least one of `B,C` has corner total at most `pi`.
Both base angles of the root triangle `XBC` are strictly below `pi/2`.
Consequently each such angle `beta` satisfies
`pi/2 < beta+s < 3pi/2` whenever `s<pi`. If `C` is good, the endpoint
support test cuts `XB`; if `B` is good, it cuts `XC`. If `s=pi`, the same
construction still works directly: its duplicate endpoint has height
`-2|XB| cos(beta+s) sin(s)=0`, and its only other new vertex has
nonnegative height because the opposite endpoint is good. This also
handles the allowed flat mantle. QED.

## CF004 corollary: a nonempty open nonconvex subcase

Use the strict CF004 parameterization

`P=aU+bB-cV`, `Q=dV+eA-fU`,

with all six coefficients positive and `a+b-c=d+e-f=1`.
Suppose

`b>1`, `e>1`, `angle UPB >= pi/2`, `angle VQA >= pi/2`.

Then the original six faces have an edge-tree unfolding. It belongs to
the four paired-star trees obtained by retaining `UV`, cutting one of
`PU,PB` in the P-star, and cutting one of `QV,QA` in the Q-star.

**Proof.** For `b>1`, set `T=U+[c/(b-1)](V-U)`. Then `V` lies inside
`UT`, and `B` lies inside `PT`. The original P-star is a facewise subset
of the mantle `PUT,PTA,PAU`. Its root apex angle is
`angle UPT=angle UPB`. The lemma therefore gives a supported full
mantle at `UT`, cutting `PU` or `PT`; restriction gives a P-star fan
supported by the line `UV`, cutting `PU` or `PB`.

Symmetrically set `W=V+[f/(e-1)](U-V)`. Then `U` lies inside `VW`, and
`A` lies inside `QW`. The Q-star is a facewise subset of the mantle
`QVW,QWB,QBV`, whose root angle is `angle VQW=angle VQA`. It has a
fan supported by `VW`, cutting `QV` or `QW`; restriction gives support
at `UV`, cutting `QV` or `QA`.

Place the two supported fans in opposite closed half-planes of their
shared edge `UV`. Each fan has disjoint face interiors, and the two
half-plane containments separate their interiors from each other. Their
two two-hinge paths, joined at `UV`, form a dual spanning tree. Every
original face remains intact. QED.

In the fixed search enumeration these four trees are `88,83,6,1`;
the geometric cut description, rather than their indices, specifies
the theorem.

The hypotheses cover a nonempty open subset of the full strict CF004
parameter domain. For example, take

`U=(0,0,0)`, `V=(1,0,0)`, `B=(3/2,1/10,0)`,
`P=(1,1/5,0)`, `A=(-1/2,0,1/10)`, `Q=(0,0,1/5)`.

The coefficients are `(a,b,c,d,e,f)=(1,2,2,1,2,2)`, so both affine
normalizations hold and `D=ad-cf=-3<0`. The core determinant
`det(V-U,B-U,A-U)=1/100` is nonzero. Moreover

`(U-P) dot (B-P) = (V-Q) dot (A-Q) = -12/25 < 0`.

Thus both root-angle inequalities are strict at this realization and
remain true in a neighborhood in the strict parameter domain. More
generally, `b>1,e>1` themselves imply nonconvexity, because
`D=(1-b)d+c(1-e)<0`.

This corollary closes only this subcase; it does not assert coverage of
every CF004 realization.
