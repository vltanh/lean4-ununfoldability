# The remaining global obstacle for CF007

This note records an exact obstruction to one proposed proof strategy. It
**does not** prove CF007 unfoldable or ununfoldable and creates no census
closure. The [local-overlap exclusion](local-overlap-minima.md) leaves a
separate global question: a locally permissible tree can still bring
remote face interiors into contact.

## 1. Two convex caps and the proposed construction

Use vertices `X,P,Q,A,B,C` and faces

\[
XAB,\ XBC,\ XCA,\ PQCA,\ BPQ,\ BPA,\ BQC.
\]

This is CF007, with `(V,E,F)=(6,11,7)`. In the census labeling,
`(0,1,2,3,4,5)=(X,P,Q,C,A,B)`.

The first three faces are a tetrahedral mantle. When `B` is off the
plane of the convex quadrilateral `PQCA`, the other four are the boundary
of a convex quadrilateral pyramid with its triangular face `ABC` removed.
The two patches share the boundary triangle `ABC`. The counterexample
below has two nondegenerate caps; it needs no limiting flat case.

A natural strategy is to develop each cap without overlap, find a shared
boundary edge supporting both developments, and glue them on opposite
sides of that line. The tetrahedral mantle has three fan cuts; the other
cap has eight spanning hinge trees. Including the three possible joining
edges gives 72 cap-preserving trees. The supported-fan theorem guarantees
at least two supporting edges for the tetrahedral mantle. The following
example proves that this strategy still need not find a common edge.

## 2. An exact example with no common supporting edge

Take

\[
\begin{aligned}
X&=(-4,2,-8),&P&=(3,-20,1),&Q&=(3,14,1),\\
A&=(0,0,0),&B&=(1,0,0),&C&=(0,1,0).
\end{aligned}
\]

The quadrilateral `PQCA` is a strictly convex trapezoid in `x=3z`.
Together with apex `B` it bounds a convex pyramid above `z=0`. The
nondegenerate tetrahedron `XABC` lies below `z=0`. The two solids meet
exactly along the filled triangle `ABC`, so their union is an embedded,
star-shaped ball with the seven specified convex exterior faces.

We use a simple exact angle test. If two angles have a common ray `w`
and other rays `u,v`, all nonzero, then

\[
\angle(u,w)+\angle(w,v)>\pi
\quad\Longleftrightarrow\quad
w\cdot\left(\frac{u}{\lVert u\rVert}
            +\frac{v}{\lVert v\rVert}\right)<0.
\tag{1}
\]

Indeed, the dot product divided by `|w|` is the sum of the two cosines;
its sign is the sign of the cosine of half their sum. For the nondegenerate
face angles used below, the cosine of half their difference is positive.

### The tetrahedral mantle cannot be supported at AC

At `A`, the sum of the two mantle angles is greater than `pi`, since

\[
(X-A)\cdot\left(\frac{B-A}{|B-A|}+\frac{C-A}{|C-A|}\right)
=-2<0.
\]

At `C`, the corresponding expression is

\[
(X-C)\cdot\left(\frac{A-C}{|A-C|}+\frac{B-C}{|B-C|}\right)
=-1-\frac5{\sqrt2}<0.
\]

The boundary face `XAC` can connect to the rest of the mantle only
through `XA` or `XC`. Retaining either hinge puts its neighboring face
across the line `AC`: at that endpoint the two consecutive corner angles
exceed a half-turn. Thus no nonoverlapping connected development of this
mantle can be supported at `AC`.

### The pyramid cap cannot be supported at AB or BC

For support at `AB`, consider its boundary face `BAP`. Its only internal
hinges are `AP` and `BP`. Both cause an immediate crossing of the support
line:

- Across `AP`, the angle sum at `A` is greater than `pi`, because
  `(P-A)` dotted with the sum of the unit rays `AB,AC` is `-17`.
- Across `BP`, the angle sum at `B` is greater than `pi`, because

  \[
  (P-B)\cdot\left(\frac{A-B}{|A-B|}+\frac{Q-B}{|Q-B|}\right)
  =-2-\frac{275}{\sqrt{201}}<0.
  \]

For support at `BC`, the boundary face is `BQC`, with internal hinges
`QC` and `QB`. Again both possibilities cross the support line:

- Across `QC`, the relevant dot product at `C` is
  `-13-10/sqrt(2)<0`.
- Across `QB`, the relevant dot product at `B` is

  \[
  \frac{12}{\sqrt2}-\frac{275}{\sqrt{405}}<0.
  \]

  The last comparison follows by squaring positive quantities:
  `275^2 > 72*405`.

A connected cap layout must retain at least one of the two internal
hinges of each boundary triangle. Consequently the upper cap cannot
support `AB` or `BC`, regardless of which spanning tree is chosen.
Together with the lower cap's failure at `AC`, this proves that **no
common supporting boundary edge exists**. No numerical layout test is
used in this argument. It rules out the supporting-half-plane strategy,
not the larger family of 72 ordinary cap-gluing layouts.

## 3. One universally nonoverlapping upper-cap development

There is still a useful partial construction. Retain `BP`, `BQ`, and
`PQ` inside the upper cap. The triangles `BPA,BPQ,BQC` form one fan at
`B`; attach the quadrilateral across `PQ`.

This four-face development always has disjoint face interiors. The
three triangular sectors at `B` have total at most `2*pi`, since they
are part of the corner of a convex pyramid. The quadrilateral and
triangle `BPA` share the same copy of `P` through `PQ,BP`; their
intervening three-face corner is a spatial trihedral corner, also of
angle at most `2*pi`. The same argument at `Q` separates the
quadrilateral from `BQC`. The remaining pairs either share a retained
edge or are triangles in the nonoverlapping fan.

The construction does not guarantee that a particular boundary edge
supports the whole cap. That missing support condition is essential to
applying the existing half-plane gluing theorem.

## 4. The two residual trees and their exact local conditions

Two useful nonsupporting cap layouts retain respectively

\[
\begin{aligned}
H_L&=\{XA,XC,PQ,PA,QB,BC\},\\
H_R&=\{XA,XC,PQ,PB,QC,AB\}.
\end{aligned}
\]

Each set is a spanning tree of the seven-face dual graph. Define

\[
\begin{aligned}
x_A&=\angle XAB+\angle XAC,&
x_C&=\angle XCA+\angle XCB,\\
a&=\angle XBA,&b&=\angle XBC,\\
u&=\angle ABP,&v&=\angle PBQ,&w&=\angle QBC,\\
s&=\angle BAP,&n&=\angle BCQ.
\end{aligned}
\]

The only retained corner sectors of these trees that can exceed a full
turn are the following:

| Tree | Necessary local conditions |
|---|---|
| `H_L` | `x_C+n <= 2*pi` and `b+v+w <= 2*pi` |
| `H_R` | `x_A+s <= 2*pi` and `a+u+v <= 2*pi` |

All other sectors are single convex-face corners, pairs of corners,
the three-triangle mantle fan at `X`, or complete spatial trihedral
corners at `P,Q`. Thus these inequalities account for all possible
**forced local sector excess** in the two trees. They are not sufficient
conditions for global nonoverlap.

There is a small additional restriction. If `x_A>pi` and `x_C>pi`, the
three lower triangle angle sums imply `a+b<pi`. Convexity of the upper
pyramid gives `u+v+w<=2*pi`, and `v<pi`. Therefore

\[
(a+u+v)+(b+v+w)=(a+b)+(u+v+w)+v<4\pi.
\]

The two conditions at `B` cannot both fail. This does not settle the
conditions at `A,C`, nor collisions between remote polygons.

For orientation only, floating-point discovery at the coordinates above
with `C=(0,1/5,0)` found `H_L,H_R` as the only two nonoverlapping trees
among all 209. This observation suggested the formulas; it is neither a
universal covering theorem nor an exact global-layout certificate.

## 5. The unresolved step

A proof using these trees still needs separating inequalities for pairs
of faces with no identified common corner. For example, in `H_L` the
copies of `B` in `BPA` and `BQC` are distinct, so their interiors can no
longer be compared merely by an angular sector at `B`. Across the two
caps there are further remote pairs. The local conditions above do not
supply separating lines for those pairs.

No argument currently shows that `H_L` or `H_R` always works when the
supporting-edge method fails, or that the full 72-tree cap family always
contains an unfolding. The exact support counterexample explains why
repeating the two-supported-fans proof alone cannot close CF007.
