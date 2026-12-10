# CF004: three nets under explicit direction conditions

This pen-and-paper theorem contains the [trapezoid case](cf004-trapezoid-subfamily.md)
and also covers upward and downward slanted top edges satisfying the
inequalities below. It does not cover every CF004 realization or change
the census count. The complete proof and both directional branches
received independent mathematical review. No Lean or sampling is used.

The supporting results are the [strict realization theorem](family-by-family.md#2-cf004-exact-parameter-space-for-strictly-convex-quadrilaterals),
the [virtual mantle reduction](cf004-hull-and-parameter-reduction.md#a-support-lemma-inherited-from-a-tetrahedron),
and the [endpoint support test](triangular-bipyramid-unfolding.md#lemma-1-two-support-tests).

## Theorem and explicit selector

Let

    U=(0,0,0), P=(p,0,0), V=(v,w,0), B=(b,t,0),
    A=(x,y,z), Q=A+V,

where x,y are arbitrary and

    p,w,t,z>0, b>=p, 0<Delta:=bw-tv<pw,
    v(b-v)>=w(t-w),
    (b-p)(b-v)+t(t-w)>=0.                              (H)

Put W=B-V and H0=sqrt(y^2+z^2). For the faces F=AUP, R=UPBV, S=UVQA, H=BVQ, I=ABQ, G=ABP, the following selector supplies a nonoverlapping edge net:

| Condition | P-star cut | Q-star cut | Joining edge | Tree |
| --- | --- | --- | --- | --- |
| A dot W > 0 | PB | QB | UV | 0 |
| A dot W <= 0 and wx+vH0 >= 0 | PB | QV | UV | 6 |
| A dot W <= 0 and wx+vH0 < 0 | PU | QV | UV | 88 |

The retained hinges are respectively {PU,PA,UV,QV,QA}, {PU,PA,UV,QA,QB}, and {PA,PB,UV,QA,QB}. The first extra inequality in (H) is automatic for t<w; the second is automatic for t>=w. The assumptions allow both signs of t-w.

## Geometry and strict realization

Write q=b-p>=0 and W_x=b-v, W_y=t-w. From Delta<pw we have tv>qw>=0, so v>0. Also W_x>0. For t>=w, this follows from bw>tv>=wv. For t<w, the final inequality qW_x+tW_y>=0 forces q>0 and W_x>0.

Define

    b_aff=pw/Delta>1, c=pt/Delta>0,
    a=1+p(t-w)/Delta.

Then P=aU+b_aff*B-cV and a+b_aff-c=1. The coefficient a is positive. This is immediate if t>=w. If t<w, its numerator is

    Delta+p(t-w)=(w-t)q+tW_x>0.

Since Q=V+A-U, the nonconvexity determinant is a-c=1-b_aff<0. The core determinant is det(B-A,U-A,V-A)=Delta*z>0. The strict CF004 parameterization proves embeddedness and strict convexity of the six faces.

Let E=(1,0,0). In the plane of R use the oriented arguments

    psi=arg(V), omega=arg(W), tau=arg(B-P).

In particular omega has the sign of t-w; it is not an unsigned angle. The assumptions give

    -pi/2<omega<psi<tau<=pi/2,
    omega+psi<=pi/2, tau-omega<=pi/2.                 (2)

Here det(V,W)=-Delta<0 and det(B-P,V)=Delta-pw<0 give the strict angle order. The two final inequalities in (H) are exactly the cosine inequalities in (2). The root angle at P is obtuse or right, and the root angle at B is acute or right.

## Supporting the P-star at UV

The virtual point T on ray UV beyond V satisfies B in the interior of PT and V in the interior of UT. The P-star is the facewise restriction of the triangular mantle at P with base U,T,A. Since angle UPT>=pi/2, the obtuse-root mantle lemma applies.

Here is the needed precise form of that lemma. In any tetrahedral mantle whose root face has apex angle at least pi/2, its opposite base edge supports a fan. If one endpoint has total mantle corner angle at most pi, cut the spoke to the other endpoint; otherwise cut the spoke to the first endpoint. To prove this, half the total apex angle s is at least the root apex angle by the spatial angle triangle inequality. Thus s>=pi/2, and the corner identity allows at most one bad base vertex. Both root base angles beta are below pi/2, so beta+s lies in [pi/2,3pi/2]. The existing endpoint support test supplies the asserted fan.

For the present P-star, the good-U condition is

    wx+vH0>=0.                                         (3)

Indeed, root R in its original xy-plane and attach F across UP. The resulting A-copy is A_F=(x,-H0). The root side of UV has functional ell(X,Y)=vY-wX<=0, and the U corner is good exactly when ell(A_F)<=0. If (3) holds, cut PB; if it fails, cut PU. In either case the chosen P-star fan supports UV.

## The branch A dot W <= 0

At V in H the angle between VQ=A and VB=W is at least pi/2. Let alpha be the S angle at Q and gamma,iota the H,I angles at Q. Then gamma<pi/2. The spatial angle triangle inequalities give alpha<=gamma+iota and iota<=alpha+gamma.

Root S above UV, attach I across QA, then H across QB, cutting QV. Since QA is parallel to UV, I lies wholly on the S-side of UV. Only the new V-copy can violate support. With beta_Q=pi-alpha and s_Q=(alpha+gamma+iota)/2, its height is

    -2|QV| cos(beta_Q+s_Q) sin(s_Q).

But pi<=beta_Q+s_Q<=pi+gamma<3pi/2, so the height is nonnegative. Therefore this Q fan supports UV. Joining it opposite the P fan chosen by (3) proves trees 6 and 88.

## The branch A dot W > 0: common preparations

Put phi=angle(E,A), so A_F=|A|(cos(phi),-sin(phi)). Also put kappa=angle(W,A)<pi/2. The spatial angle triangle inequality gives phi<pi/2+|omega|. It follows from (2) that phi+psi<pi:

- If omega>=0, use omega+psi<=pi/2.
- If omega<0, use psi-omega<tau-omega<=pi/2.

Thus U is good, and the P fan cut at PB supports UV. Develop this fan by attaching F across PU and G across PA.

The new B-copy in G lies on the circular arc

    P+|PB|(cos(theta),sin(theta)), -tau<=theta<=tau.     (4)

Indeed let phi_P=angle(E,A-P) and gamma_P=angle(A-P,B-P). The planar direction of PB_new is theta=gamma_P-phi_P, and |theta|<=tau follows from the spatial angle triangle inequality.

This arc gives two useful bounds. First every point of the arc has height at most |PB|sin(tau)=t. Thus all of F and G lie in Y<=t. Second every point of the arc is on the R-side of the line VB. Its outward normal n=(-W_y,W_x) has angle nu=omega+pi/2. By (2), tau<=nu<pi. The maximum of cos(nu-theta) on the interval in (4) is at theta=tau. To include the case nu+tau>pi explicitly: there is no interior maximum of cosine in [nu-tau,nu+tau] contained in [0,2pi), and

    cos(nu-tau)-cos(nu+tau)=2 sin(nu) sin(tau)>=0.

Hence n dot (B_new-B)<=0.

## First acute-H subcase: phi+omega>=0

We also have phi+omega<pi. If omega>=0, use phi<pi/2+omega and 2omega<omega+psi<=pi/2. If omega<0, use phi<pi/2-omega. Therefore

    det(W,A_F-V)=-|W||A|sin(phi+omega)-Delta<0.

The root vertices and both other vertices A_F,B_new are on the R-side of VB. Together with UV support, the entire P fan lies in the closed corner cone of R at V.

Use the Q fan cut at QB: attach S across UV, H across QV, and I across QA. The faces S and I are on the opposite side of UV from the P fan. The faces R,S,H form an internally disjoint V-star fan, so H avoids the interior of the entire R corner cone at V. This separates H from the P fan and proves tree 0 in this subcase.

## Second acute-H subcase: phi+omega<0

Necessarily omega<0, so t<w, and phi<-omega. Put alpha=angle(V,A). In the development with S on the opposite side of UV from R, the directed vector VQ has angle psi+alpha. Since

    alpha<=psi+phi<psi-omega<pi/2,

and psi<pi/2, its height is positive. Thus Q lies strictly above Y=w, while V has height w>t.

The directed vector VB_H in H has angle

    beta_H=psi+alpha-kappa.

The triangle inequality kappa<=alpha+psi-omega gives beta_H>=omega. Conversely, alpha<=psi+phi and kappa>=-omega-phi give

    beta_H<=2psi+omega+2phi<2psi-omega<pi-omega.

For -pi/2<omega<0, every angle in [omega,pi-omega] has sine at least sin(omega). Therefore

    height(B_H)=w+|W|sin(beta_H)>=w+|W|sin(omega)=t.

All three vertices of H lie in Y>=t. Both F and G lie in Y<=t by (4), so H cannot overlap either of them in its interior. The pair R,H is disjoint by the local V-star fan. The remaining cross-star pairs are separated by UV, because S and I lie on its opposite side from the supported P fan. Finally each P- or Q-star fan is internally disjoint. This proves tree 0 in the last subcase.

## Scope

The proof covers every downward top edge t<w whose B corner is at most pi/2, as long as the strict nonconvex realization (b_aff>1, equivalently Delta<pw) and obtuse-P conditions hold. It also covers upward top edges satisfying omega+psi<=pi/2. Upward configurations beyond that angular bound, downward configurations with an obtuse B corner, and general CF004 realizations without the parallelogram relation remain outside this theorem.


## Exact fixtures for both slant directions

An upward example is

    p=20, v=10, w=1, b=30, t=2,
    A=(x,y,z), z>0, Q=A+V.

Here Delta=10, the affine coefficients are (a,b_aff,c)=(3,2,4),
and both additional inequalities are strict. Thus the theorem extends
beyond the trapezoid equality a=1 into a genuine region with a>1.

A downward example is

    p=3, v=5/2, w=2, b=4, t=1,
    A=(10,0,1), Q=A+V.

Here Delta=11/2, (a,b_aff,c)=(5/11,12/11,6/11), and the
nonconvexity determinant is -1/11. It actually uses the new horizontal
separation argument. Indeed W=(3/2,-1,0), A dot W=15>0, and the
direct F-copy is A_F=(10,-1), with

    det(W,A_F-V)=3>0.

Thus that copy is outside the R corner cone at V, so the earlier
corner-cone proof alone would not apply. The horizontal separation of
F,G from H supplies the missing nonoverlap proof.
