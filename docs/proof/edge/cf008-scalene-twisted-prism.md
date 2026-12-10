# CF008: every centered twist of a scalene triangular prism unfolds

This is a pen-and-paper theorem for a complete nonconvex geometric class,
not a universal CF008 theorem. The bases may be arbitrary scalene
triangles, with any positive height. No limiting or small-perturbation
hypothesis is used in the unfolding proof.

## 1. Statement

Let \(b_0,b_1,b_2\) be any nondegenerate triangle in a horizontal plane,
listed counterclockwise as viewed from above. Let \(o\) be its
circumcenter and let \(h>0\). Form a congruent top
triangle by rotating the bottom triangle about the vertical line through
\(o\) through an arbitrary angle \(\theta\), then translating upward
by \(h\); positive rotation is counterclockwise. Write its vertices as
\(u_0,u_1,u_2\), with the same labels
before and after the rigid motion. Give the resulting surface these
eight original triangular faces (indices modulo three):

\[
 B=b_0b_1b_2,\quad U=u_0u_1u_2,\quad
 L_i=b_i b_{i+1}u_{i+1},\quad R_i=b_i u_{i+1}u_i.
\]

**Theorem.** Whenever this surface is an embedded sphere, it has a
nonoverlapping original-edge unfolding. Keep every cross-edge
\(b_i u_{i+1}\), keep \(b_1u_1,b_2u_2\), and keep the two base
edges \(b_1b_2,u_1u_2\). These seven retained hinges form a dual
spanning tree and always unfold without overlap. Equivalently, cut

\[
 \boxed{b_0b_1,\quad b_0b_2,\quad b_0u_0,\quad
         u_0u_1,\quad u_0u_2.}                     \tag{1}
\]

The same assertion holds after either cyclic relabeling. Thus all three
corresponding double-star cut trees work throughout this class.

This includes strictly nonconvex examples for every base triangle and
height: if \(\beta_i\) are the base triangle angles, every twist

\[
                  0<\theta<\min_i\beta_i            \tag{2}
\]

gives an embedded nonconvex sphere. Section 5 proves this directly.
The broader unfolding theorem needs only embeddedness; condition (2)
is a sufficient explicit parameter range, not a restriction on that
theorem.

In the census labels CF008 use

\[
 (b_0,b_1,b_2)=(0,1,2),\qquad (u_0,u_1,u_2)=(4,3,5).
\]

Then the cuts in (1) are exactly `01,02,04,34,45`.

## 2. A general metric lemma for congruent triangular bases

The following elementary lemma isolates the planar argument. It applies
to more metrics than the spatial family in Section 1.

Suppose the two triangular bases have the same corresponding side
lengths \(a_0,a_1,a_2\), the three corresponding edges \(b_i u_i\)
have a common length \(p>0\), and the other cross-edges
\(b_i u_{i+1}\) have possibly different lengths \(q_i\). Require
all lateral triangles to have positive area. Define

\[
 y_i=\frac{q_i^2-p^2-a_i^2}{2p},\quad
 x_i=\sqrt{a_i^2-y_i^2}>0,\quad
 v_i=(x_i,y_i),\quad
 \varphi_i=\arg v_i\in(-\pi/2,\pi/2).             \tag{3}
\]

Here positivity of \(x_i\) is exactly the strict triangle inequality
for \((a_i,p,q_i)\). Let \(\beta_i\) denote the angle at vertex
\(b_i\) in the triangular base.

**Metric lemma.** The cut set (1) gives a nonoverlapping unfolding if

\[
 |\varphi_0-\varphi_1|\le\pi-\beta_1,
 \qquad
 |\varphi_2-\varphi_1|\le\pi-\beta_2.             \tag{4}
\]

These are explicit, non-infinitesimal sufficient conditions. They do
not assume that the two bases are equilateral.

**Proof.** Put \(w=(0,p)\), set \(P_0=0\), and define

\[
 P_{i+1}=P_i+v_i,\qquad Q_i=P_i+w\qquad(0\le i\le3),
\]

where the vertices with subscript three are new copies of those with
subscript zero. Place the lateral faces at

\[
 P_iP_{i+1}Q_{i+1},\qquad P_iQ_{i+1}Q_i.
\]

They have the correct edge lengths, since

\[
 |v_i|=a_i,\quad |w|=p,\quad
 |v_i+w|^2=a_i^2+p^2+2py_i=q_i^2.
\]

The two triangles of each pair fill one parallelogram. Since every
\(x_i>0\), the three parallelograms occupy successive disjoint open
vertical strips. Their interiors are pairwise disjoint.

Attach the lower base triangle along \(P_1P_2\), on the right side of
the directed line \(P_1P_2\), and attach the upper base along
\(Q_1Q_2\), on its left side. Corresponding triangle side lengths agree,
so these are rigid copies of the two original bases.

The middle parallelogram is separated from each base by its relevant
edge line. To handle the left parallelogram, use the common vertices
\(P_1\) and \(Q_1\). At \(P_1\), its angular wedge lies between
directions \(\pi/2\) and \(\varphi_0+\pi\); the lower triangle
occupies the wedge between \(\varphi_1-\beta_1\) and
\(\varphi_1\). These wedges have disjoint interiors precisely under
the sufficient inequality

\[
                  \varphi_0-\varphi_1\le\pi-\beta_1.
\]

At \(Q_1\), the upper triangle's wedge ends at
\(\varphi_1+\beta_1\), while the left parallelogram's wedge begins
at \(\varphi_0+\pi\). The sufficient inequality is

\[
                  \varphi_1-\varphi_0\le\pi-\beta_1.
\]

Convexity puts each whole triangle or parallelogram inside its wedge,
so these are global separation statements for those pairs. The same
argument at \(P_2,Q_2\) handles the right parallelogram under the two
inequalities equivalent to
\(|\varphi_2-\varphi_1|\le\pi-\beta_2\).

Finally, the lower and upper base triangles cannot meet. For the affine
functional

\[
                    J(z)=\det(v_1,z-P_1),
\]

the lower base satisfies \(J\le0\), whereas the upper base satisfies

\[
                    J\ge\det(v_1,w)=p x_1>0.
\]

This proves nonoverlap of every face pair. The lateral faces retain a
five-hinge path, and the bases attach to it as two leaves. Thus the
seven retained hinges are a spanning tree, as required. QED.

### Intrinsic curvature interpretation

The metric lemma has a coordinate-free consequence. In these
congruent-base, equal-spoke metrics the total angle at the corresponding
vertices is

\[
 \Theta(b_i)=\beta_i+\pi+\varphi_{i-1}-\varphi_i,
 \qquad
 \Theta(u_i)=\beta_i+\pi+\varphi_i-\varphi_{i-1}.       \tag{5}
\]

To see this, keep the two panels neighboring the corresponding spoke
uncut. At the lower endpoint their union fills the angular interval from
\(\varphi_i\) through the vertical direction to
\(\varphi_{i-1}+\pi\), whose length is
\(\pi+\varphi_{i-1}-\varphi_i\). At the upper endpoint the
complementary band angle is \(\pi+\varphi_i-\varphi_{i-1}\).
Add the base angle \(\beta_i\). This computes the intrinsic angles
without assuming that the whole band or either base is already a net.

Thus both corresponding vertices have nonnegative Gaussian curvature
if and only if

\[
 |\varphi_i-\varphi_{i-1}|\le\pi-\beta_i.          \tag{6}
\]

**Corollary.** Every octahedral metric with congruent opposite triangular
bases, equal corresponding spoke lengths, and nonnegative curvature at
all six vertices has a nonoverlapping edge unfolding. Its spatial
realization need not have parallel base planes or any rotation symmetry.
All three double-star cut trees above work.

More generally, only the two corresponding vertex pairs whose spokes
are retained need nonnegative curvature. If at most one of the three
pairs contains a negative-curvature vertex, choose that pair as the
seam. The two remaining inequalities (6) are exactly (4), and the same
proof works. In particular, this covers every such metric with at most
one negative-curvature vertex. No claim that arbitrary octahedral
metrics satisfy the congruence/equal-spoke hypotheses is made.

## 3. Exact spatial metric formulas

Return to the spatial family in Section 1. Translate the circumcenter
to the origin, identify its plane with the complex plane, and orient the
base vertices counterclockwise. Let \(R>0\) be the circumradius.
Every corresponding spoke has the same length

\[
                   p^2=h^2+4R^2\sin^2(\theta/2).     \tag{7}
\]

Let \(\gamma_i\in(0,2\pi)\) be the counterclockwise central angle
from \(b_i\) to \(b_{i+1}\) containing no other base vertex. The
inscribed-angle theorem gives

\[
 \gamma_i=2\beta_{i+2},\qquad
 a_i=2R\sin\beta_{i+2}.
\]

The cross-edge length is

\[
 q_i^2=h^2+2R^2\bigl(1-\cos(\theta+2\beta_{i+2})\bigr).
\]

Subtracting (7) and \(a_i^2\) and using elementary sum identities
therefore gives

\[
 \frac{q_i^2-p^2-a_i^2}{2pa_i}
   =K\cos(\beta_{i+2}+\theta/2),\qquad
 K=\frac{2R\sin(\theta/2)}p,\qquad |K|<1.           \tag{8}
\]

The strict bound follows from \(h>0\). In particular all the square
roots in (3) are positive, and

\[
 \varphi_i=\arcsin\!\left(K\cos(\beta_{i+2}+\theta/2)\right).
                                                               \tag{9}
\]

There is no numerical angle computation in these identities.

## 4. The angle inequalities always hold

For fixed \(|K|<1\), the real function

\[
                   g(t)=\arcsin(K\cos t)
\]

is 1-Lipschitz. Indeed,

\[
 |g'(t)|=\frac{|K\sin t|}{\sqrt{1-K^2\cos^2t}}
          \le |K|<1,
\]

where the displayed inequality is equivalent to
\(\sin^2t\le1-K^2\cos^2t\). The mean-value theorem proves the
Lipschitz bound for any two real arguments.

Equation (9) now implies

\[
 |\varphi_0-\varphi_1|
       \le |\beta_2-\beta_0|
       <\beta_2+\beta_0=\pi-\beta_1,
\]

and similarly

\[
 |\varphi_2-\varphi_1|
       \le |\beta_1-\beta_0|
       <\beta_1+\beta_0=\pi-\beta_2.
\]

All triangle angles are positive, so the strict inequalities are valid.
The metric lemma proves the theorem. The same argument works at each
cyclically chosen middle panel, proving all three asserted cut trees.

## 5. A whole explicit nonconvex parameter range

This section verifies (2); it does not appeal to the unfolding theorem
as evidence for spatial embeddedness.

Fix \(0<\theta<\min\beta_i\), so in particular \(0<\theta<\pi/3\).
At height \(\lambda h\), \(0<\lambda<1\), the corresponding spokes
and crossing edges meet that plane at

\[
 A_i=((1-\lambda)+\lambda e^{i\theta})b_i,
 \qquad
 D_i=(1-\lambda)b_i+\lambda e^{i\theta}b_{i+1}.
\]

The section of the lateral surface follows the cycle
\(A_0,D_0,A_1,D_1,A_2,D_2\). The complex number

\[
 M=(1-\lambda)+\lambda e^{i\theta}
\]

is nonzero and has argument \(\psi\in(0,\theta)\). Divide the
section by this similarity. Its outer vertices are now the original
\(b_i\), while

\[
 D'_i=b_i+c(b_{i+1}-b_i),\qquad
 c=\frac{\lambda e^{i\theta}}M,
 \qquad 1-c=\frac{1-\lambda}M.
\]

Thus the small inward triangle
\(T_i=\operatorname{conv}(b_i,b_{i+1},D'_i)\) has angles
\(\theta-\psi\) at \(b_i\) and \(\psi\) at \(b_{i+1}\),
and its third vertex is strictly to the left of the directed base edge.
Both displayed angles are smaller than the corresponding angles of the
base triangle. Consequently \(D'_i\) lies strictly inside that base
triangle.

At a shared base vertex \(b_i\), the wedges occupied by \(T_{i-1}\)
and \(T_i\) have total angle

\[
                  \psi+(\theta-\psi)=\theta<\beta_i.
\]

They have a strict angular gap. Each triangle lies in its corresponding
wedge, so the two triangles meet exactly at \(b_i\). This treats all
three pairs. Hence the three inward triangles have disjoint interiors
and only the prescribed pairwise vertex contacts. Replacing each base
edge by the two sides through \(D'_i\) produces a simple six-edge
polygon. The same is true before dividing by \(M\).

At every interior height the six side-face sections therefore have
exactly their prescribed intersections. The two base planes introduce
only the original base edges and vertices, so the eight spatial
triangles form an embedded sphere. All face areas are positive because
each side triangle has two distinct vertices in one horizontal plane
and its third vertex in the other plane.

Every section is nonconvex. With \(e=b_{i+1}-b_i\),

\[
 \det(A_{i+1}-A_i,D_i-A_i)
       =\lambda(1-\lambda)|e|^2\sin\theta>0.
\]

Thus the turn at \(D_i\) in the six-edge section is strictly negative.
A convex solid cannot have such a planar section. This proves the
nonconvexity claim for the whole range (2), for every positive height
and every nondegenerate, possibly obtuse or very thin, base triangle.

## 6. Scope

This theorem goes beyond the equilateral strip construction: its bases
can have arbitrary unequal side lengths and its three cross-edge
lengths \(q_i\) can be unequal. The metric lemma also gives explicit
sufficient inequalities for congruent-base, equal-spoke metrics without
assuming a centered twist in space.

It does not establish unfoldability of arbitrary noncongruent bases,
unequal spoke lengths, or a general octahedral realization. It therefore
does not close CF008 or prove the global six-vertex lower bound. No
claim of novelty is made without a further literature audit. No Lean,
build, CI, or external solver certificate is used in the proof.
