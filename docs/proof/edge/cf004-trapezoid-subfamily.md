# CF004: three nets for a trapezoid/parallelogram subfamily

This is a complete pen-and-paper theorem for the parameter domain below.
It is a proper subfamily of CF004 and does not change the census count.
The proof uses neither numerical sampling nor Lean.

## 1. Theorem and explicit cut rule

Let \(p,b,v,w,x,y,z\) be real numbers with
\[
 0<\delta:=b-v<p\le b,\qquad w>0,\quad z>0.
\]
The coordinates \(x,y\) are unrestricted. Put
\[
\begin{aligned}
 U&=(0,0,0),&P&=(p,0,0),&V&=(v,w,0),\\
 B&=(b,w,0),&A&=(x,y,z),&Q&=A+V.
\end{aligned}
\]
The original faces are
\[
 F=AUP,\quad R=UPBV,\quad S=UVQA,\quad
 H=BVQ,\quad I=ABQ,\quad G=ABP.
\]
Then these six intact faces admit a nonoverlapping edge unfolding.
Write \(h=\sqrt{y^2+z^2}>0\). The following rule chooses one of three nets:

| Condition | Cut at \(P\) | Cut at \(Q\) | Retained original edges | Census index |
|---|---|---|---|---:|
| \(x\ge0\) | \(PB\) | \(QB\) | \(PU,PA,UV,QV,QA\) | 0 |
| \(x<0,\ wx+vh\ge0\) | \(PB\) | \(QV\) | \(PU,PA,UV,QA,QB\) | 6 |
| \(x<0,\ wx+vh<0\) | \(PU\) | \(QV\) | \(PA,PB,UV,QA,QB\) | 88 |

In each row, the three faces at \(P\) form one fan, the three at \(Q\)
form another, and their joining edge is \(UV\). The retained edges form
a dual spanning tree. The geometric edge lists specify the theorem
independently of the enumeration indices.

The two triangular faces \(F,H\) lie in parallel planes, \(R\) is a
trapezoid, and \(S\) is a parallelogram. The theorem permits arbitrary
height and lateral position of \(A\); it does not require \(y=0\).

## 2. The displayed coordinates are eligible realizations

Put \(c=p/\delta>1\). Then
\[
 P=U+cB-cV,\qquad Q=V+A-U.
\]
Thus the [strict CF004 coefficients](family-by-family.md#2-cf004-exact-parameter-space-for-strictly-convex-quadrilaterals)
are \((a,b_{\rm aff},c_{\rm aff},d,e,f)=(1,c,c,1,1,1)\).
They are all positive, both affine coefficient sums are one, and
\[
 ad-c_{\rm aff}f=1-c<0,\qquad
 \det(B-A,U-A,V-A)=\delta wz>0.
\]
The parameterization theorem proves embeddedness, strict face convexity,
and nonconvexity of the solid. Also
\[
 q:=b-p\ge0,\qquad v=b-\delta\ge p-\delta>0.
\]

At each of the trivalent vertices \(P,Q,V\), the three pairwise angles
of its spatial edge rays have sum at most \(2\pi\). Consequently a
development of its three face sectors has disjoint interiors. This
[fan fact](triangular-bipyramid-unfolding.md#1-supporting-fan-unfoldings-of-a-triangular-mantle)
will handle both internal fan overlap and the final corner-wedge
separation.

## 3. An obtuse root face supports its opposite edge

**Lemma.** For a triangular mantle with apex \(X\) and base vertices
\(L,M,N\), suppose \(\angle LXM\ge\pi/2\). Then \(LM\) supports a
fan obtained by cutting \(XM\) if the total mantle corner at \(L\)
is at most \(\pi\), or cutting \(XL\) otherwise.

**Proof.** Let \(2s\) be the total apex angle and \(t_L,t_M,t_N\)
the three base-corner totals. The spatial angle triangle inequality gives
\[
 s\ge\angle LXM\ge\pi/2.
\]
The three triangle angle sums give
\[
 t_L+t_M+t_N+2s=3\pi.
\]
Since \(t_N>0\), the two root endpoints cannot both have corner total
greater than \(\pi\). Both base angles of the root triangle \(XLM\)
are strictly less than \(\pi/2\). Each such angle \(\beta\) therefore
satisfies
\[
 \pi/2\le\beta+s\le3\pi/2.
\]
The [endpoint support test](triangular-bipyramid-unfolding.md#lemma-1-two-support-tests)
now applies: a good \(L\) permits cutting \(XM\); if \(L\) is bad,
\(M\) is good and cutting \(XL\) works. In the possible flat case
\(s=\pi\), the duplicate-endpoint height is zero and the same
containment follows directly. \(\square\)

## 4. Choosing the \(P\)-fan

Set \(\eta=p-\delta>0\) and
\[
 T=\frac p\eta V.
\]
Then
\[
 V=\frac{\eta}{p}T,\qquad
 B=\frac{\delta}{p}P+\frac{\eta}{p}T.
\]
Thus \(V\) is inside \(UT\) and \(B\) inside \(PT\). The actual
\(P\)-star is a facewise subset of the triangular mantle
\[
 PUT,\quad PTA,\quad PAU:
\qquad R\subset PUT,\quad G\subset PTA,\quad F=PAU.
\]
These inclusions persist under each corresponding fan development.
A cut at \(PT\) corresponds to a cut at \(PB\).

Since \(PT=(p/\eta)(q,w,0)\), while \(PU\) points along the negative
first axis, we have \(\angle UPT\ge\pi/2\). The preceding lemma
applies to the root face \(PUT\).

Place \(R\) in its original \(xy\)-plane and use
\[
 \ell(X,Y)=vY-wX
\]
for the line \(UV=UT\). The root triangle lies in \(\ell\le0\).
Attaching \(F\) across \(UP\) puts its \(A\)-copy at
\(A_F=(x,-h)\). The total mantle corner at \(U\) is at most \(\pi\)
exactly when
\[
 \ell(A_F)=-wx-vh\le0. \tag{1}
\]
To verify this equivalence, put
\(\psi=\angle PUT\in(0,\pi/2)\) and
\(\phi=\angle PUA\in(0,\pi)\). The total is \(\psi+\phi<3\pi/2\),
and \(\ell(A_F)\) has the sign of \(-\sin(\psi+\phi)\).

If (1) holds, cut \(PT\), hence \(PB\). Otherwise cut \(PU\).
In both cases the full mantle, and therefore the actual \(P\)-fan,
lies in \(\ell\le0\). For \(x\ge0\), (1) always holds.

## 5. When \(x\le0\), a supported \(Q\)-fan finishes the proof

Root the parallelogram \(S\) above \(UV\). Let \(\alpha\) be its
angle at \(Q\), so its angle at \(V\) is
\(\beta=\pi-\alpha\). Let \(\gamma,\iota\) be the angles at \(Q\)
in \(H,I\), respectively, and put
\[
 2s=\alpha+\gamma+\iota.
\]

Attach \(I\) across \(QA\). Since \(QA\parallel UV\) is the
opposite edge of \(S\), the entire triangle \(I\) lies on the
\(S\)-side of \(UV\). Next attach \(H\) across \(QB\), cutting
\(QV\). Only the duplicate \(V\) can violate support at \(UV\).
Its signed height is the standard fan expression
\[
 -2|QV|\cos(\beta+s)\sin s.
\]
The spatial \(Q\)-rays are noncoplanar, so \(\sin s>0\).

At \(V\), the angle of \(H\) is between \(VQ=A\) and
\(VB=\delta(1,0,0)\). It is at least \(\pi/2\) when \(x\le0\),
so \(\gamma<\pi/2\). The spatial angle inequalities
\[
 \alpha\le\gamma+\iota,\qquad \iota\le\alpha+\gamma
\]
then give
\[
 \pi\le\beta+s
 =\pi-\frac\alpha2+\frac{\gamma+\iota}{2}
 \le\pi+\gamma<\frac{3\pi}{2}.
\]
The duplicate \(V\) is on the correct side. Every other vertex
belongs to \(S\) or \(I\), so the entire \(Q\)-fan is supported
by \(UV\).

For \(x<0\), glue this fan to the supported \(P\)-fan from Section 4
on opposite sides of \(UV\). This proves the second and third rows
of the selector.

## 6. When \(x\ge0\), a corner wedge separates the last triangle

Use the \(P\)-fan cut at \(PB\): attach \(F\) across \(PU\) and
then \(G\) across \(PA\). Section 4 puts this fan in \(\ell\le0\).
We claim it also lies below the line \(VB\), namely in \(Y\le w\).

Let \(E=(1,0,0)\), and put
\[
 \phi=\angle(E,PA),\qquad
 \tau=\angle(E,PB),\qquad
 \gamma_P=\angle(PA,PB).
\]
Since \(PB=(q,w,0)\) with \(q\ge0\), we have
\(0<\tau\le\pi/2\). The developed \(PA\)-ray has argument
\(-\phi\), and the new \(PB\)-ray in \(G\) has argument
\(\gamma_P-\phi\). Thus the new \(B\)-copy has height
\[
 |PB|\sin(\gamma_P-\phi)\le |PB|\sin\tau=w.
\]
Here the spatial angle triangle inequality gives
\(\lvert\gamma_P-\phi\rvert\le\tau\), and sine is increasing
on \([-\tau,\tau]\). The other vertices are those of \(R\),
with heights \(0,w\), and \(A_F\), with height \(-h\).
Every point of the \(P\)-fan therefore lies in
\[
 \{\ell\le0,\ Y\le w\},
\]
which is exactly the closed corner wedge of \(R\) at \(V\),
bounded by the rays \(VU,VB\).

Now place \(S\) opposite \(R\) across \(UV\). Cut \(QB\) in the
\(Q\)-star, attaching \(I\) across \(QA\) and \(H\) across \(QV\).
Both \(S\) and \(I\) lie in \(\ell\ge0\), because \(QA\parallel UV\),
so their interiors avoid the \(P\)-fan.

The three faces \(R,S,H\) form a developed fan at \(V\), retaining
\(UV,QV\). Their three corner sectors have disjoint interiors.
Hence \(H\) avoids the interior of the entire corner wedge of \(R\)
at \(V\). That wedge contains the whole \(P\)-fan, so \(H\) cannot
overlap any of its faces in their interiors.

Finally, \(S,H,I\) are themselves an internally nonoverlapping
\(Q\)-fan. All six face interiors are therefore disjoint. This proves
the first row and completes the theorem.

## 7. Consequence and scope

The [longer-edge counterexample](cf004-fixed-hinge-obstruction.md#7-the-longer-mixed-edge-does-not-suffice)
has \(p=20,b=30,v=28,w=1,x=10,y=0,z=1/100\). Its nine
\(AU\)-joined paired-star nets fail, but the first row above supplies
a successful \(UV\)-joined net. More generally, this entire displayed
parameter class is unfoldable, including arbitrarily small positive
\(z\).

This theorem does not assert that these three trees, the nine
\(UV\)-joined trees, or all 36 paired-star trees cover arbitrary
CF004 realizations. The full incidence family remains open.
