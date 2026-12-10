# Every convex-faced combinatorial prism has a vertex unfolding

## Theorem

Let \(n\ge3\). Every embedded polyhedral sphere whose face incidence is
that of an \(n\)-gonal prism, and whose original faces are convex, has a
nonoverlapping vertex unfolding preserving every original face.

The two cap planes need not be parallel, and geometric convexity of the
solid is not assumed. Flat face corners are allowed. The proof uses one
explicit face chain and parallel supporting lines. It is a static-layout
theorem, not a continuous-motion theorem.

This extends the repository's explicit triangular-prism construction to
arbitrary convex-faced combinatorial prisms. For \(n\ge4\) every original
face is nontriangular, so this is an infinite family beyond the existing
at-most-two-nontriangular-face theorem. The proof below is self-contained;
no claim of priority in the literature is made.

## 1. Weak support pairs and strips

Call two distinct vertices \(a,b\) of a polygon a **weak support pair** if
some nonconstant linear functional on its face plane is minimized at \(a\)
and maximized at \(b\). The extrema need not be unique. The polygon is
two-dimensional, so the two supporting values differ strictly.

Choosing this functional as the horizontal coordinate gives an isometric
planar placement in a vertical strip of positive width, with \(a\) on the
left boundary and \(b\) on the right. Either orientation of the planar copy
is available by changing the sign of the vertical coordinate. Thus a face's
required source orientation can always be respected.

Faces placed in successive such strips have disjoint interiors. The next
face can be translated vertically until its entry equals the preceding
face's exit. Nonunique extreme points can create additional boundary
contacts, which the repository's definition allows; they are not counted
as retained hinges. A convex endpoint face can likewise be placed wholly
in an outer half-plane using a supporting line through any selected vertex.

We will use two elementary facts about convex quadrilaterals.

### Lemma 1: both diagonal pairs are available

For a nondegenerate convex quadrilateral \(ABCD\), both \((A,C)\) and
\((B,D)\) are weak support pairs.

**Proof.** The line through \(B,D\) places \(A,C\) in opposite closed
half-planes. Project perpendicular to this line, with sign chosen toward
\(C\). Then

\[
x(A)\le x(B)=x(D)\le x(C).
\]

The total width is positive because the quadrilateral is two-dimensional.
This proves the claim for \((A,C)\); interchange the diagonals for the
other pair. If the quadrilateral is strictly convex the two extrema are
unique. The same weak conclusion includes a flat corner. ∎

### Lemma 2: one of either pair of opposite edges is available

For a nondegenerate convex quadrilateral \(ABCD\), at least one of the
adjacent-vertex pairs \((A,B)\) and \((C,D)\) is a weak support pair.

**Proof.** Write the four interior angles as
\(\alpha_A,\alpha_B,\alpha_C,\alpha_D\). Their sum is \(2\pi\), so at
least one of

\[
\alpha_A+\alpha_B\le\pi,
\qquad
\alpha_C+\alpha_D\le\pi
\]

holds. It suffices to prove that the first inequality makes \((A,B)\)
available.

Place \(A=(0,0)\) and \(B=(\ell,0)\), with \(\ell>0\), and the rest
of the convex quadrilateral above the line \(AB\). Since both endpoint
angles are positive and their sum is at most \(\pi\), neither is flat.
The directions of \(AD\) and \(BC\) have angles

\[
\theta_D=\alpha_A,
\qquad \theta_C=\pi-\alpha_B,
\qquad 0<\theta_D\le\theta_C<\pi.
\]

Choose the unit horizontal direction with angle

\[
\phi=\frac{\theta_D+\theta_C}{2}-\frac\pi2.
\]

Then \(-\pi/2<\phi<\pi/2\), so its scalar product with \(AB\) is
strictly positive. Its scalar product with \(AD\) is nonnegative, and
with \(BC\) is nonpositive, because their relative angles are

\[
\frac\pi2-\frac{\theta_C-\theta_D}{2},
\qquad
\frac\pi2+\frac{\theta_C-\theta_D}{2}
\]

respectively. A convex polygon lies in the interior wedge between its two
incident edge rays at each vertex. Consequently this projection is
minimized at \(A\) and maximized at \(B\). Its width is positive by the
strict scalar product with \(AB\).

When the angle sum is strict, the two extrema are unique. At equality,
\(AD\) and \(BC\) are parallel supporting edges, which is precisely the
weak case needed for rectangles. The other inequality gives \((C,D)\)
by relabeling. ∎

## 2. Prism labels

Let the two intact caps have cyclic vertices

\[
U_0,U_1,\ldots,U_{n-1},
\qquad
V_0,V_1,\ldots,V_{n-1}.
\]

Write the lateral faces as

\[
Q_i=U_iU_{i+1}V_{i+1}V_i,
\qquad 0\le i<n,
\]

with indices modulo \(n\). All \(2n\) vertices are distinct. Denote the
caps by \(U\) and \(V\).

In both parity cases the face order will be

\[
\boxed{U,Q_0,Q_1,\ldots,Q_{n-1},V}.
\]

We only need to choose the successive hinge labels
\(h_0,h_1,\ldots,h_n\), where \(Q_i\) uses \(h_i,h_{i+1}\) as its
entry and exit.

## 3. Odd \(n\): diagonal ports throughout

For \(0\le i\le n\), put

\[
h_i=\begin{cases}
U_i,&i\text{ even},\\
V_i,&i\text{ odd}.
\end{cases}
\]

Every pair \((h_i,h_{i+1})\) is a diagonal of \(Q_i\), hence is
available by Lemma 1. The first hinge is \(h_0=U_0\), and because \(n\)
is odd the last is \(h_n=V_0\). Thus the chain starts on cap \(U\) and
ends on cap \(V\), as required.

The hinges are distinct: they include the two different vertices
\(U_0,V_0\), and exactly one vertex with each other index.

## 4. Even \(n\): one cap-edge pair changes the parity

Apply Lemma 2 to the opposite cap edges
\(U_0U_1\) and \(V_0V_1\) of \(Q_0\). One of these is a weak support
pair. Exchange the names of the two caps if necessary, so that
\((U_0,U_1)\) is available.

Set \(h_0=U_0\), and for \(1\le i\le n\) put

\[
h_i=\begin{cases}
U_i,&i\text{ odd},\\
V_i,&i\text{ even}.
\end{cases}
\]

Now \(Q_0\) uses the available adjacent pair \((U_0,U_1)\). Every
later \(Q_i\) uses a diagonal pair, supplied by Lemma 1. Since \(n\)
is even, \(h_n=V_0\), so again the two endpoints attach to different
caps. All hinge labels are distinct for the same reason as in the odd case.

Using only diagonal pairs would instead close up after one even circuit.
The adjacent pair is the required parity change; it also handles the
rectangular prism without a generic-position assumption.

## 5. Assemble the unfolding

Place cap \(U\) wholly in \(x\le0\), with \(h_0\) at the origin and
a supporting line through \(h_0\) on \(x=0\).

Place \(Q_0\) in a strip with entry \(h_0\) on its left boundary and
exit \(h_1\) on its right boundary. Inductively place each next lateral
face in the next strip, translating its entry to the preceding exit.
Every strip has positive width. Finally place cap \(V\) in the right
outer half-plane, with its vertex \(h_n\) at the last exit.

The open strips and the two outer open half-planes are disjoint. Hence
the interiors of all \(n+2\) intact faces are pairwise disjoint. Retain
only the original vertex connections

\[
U\;\mathbin{-}_{h_0}\;Q_0
\;\mathbin{-}_{h_1}\;Q_1
\;\cdots\;\mathbin{-}_{h_{n-1}}\;Q_{n-1}
\;\mathbin{-}_{h_n}\;V.
\]

This is a connected face chain. Each original vertex is used at most once
as a hinge, so the connections cannot interleave in any source vertex's
cyclic link. Additional copies of an original vertex remain separated;
incidental boundary contacts add no retained connection.

All faces are isometric to the originals and none has been cut internally.
This completes the proof. ∎

## Consequence for a counterexample search

A convex-faced vertex-ununfoldable polyhedron cannot have the incidence
of any polygonal prism. The exclusion is geometric and uniform: it does
not depend on edge lengths, cap alignment, dihedral angles, or numerical
search. It rules out a family with arbitrarily many nontriangular faces.
