# Convex small families: literature scope and a cube reduction

This note records proved reductions and the precise remaining gap. It does
**not** prove universal edge-unfoldability of an arbitrary convex
combinatorial cube, or close any additional incidence in the census. No Lean
statement or compilation is part of this note.

## 1. What the available literature supplies

The following distinctions matter when using convexity to prove a lower
bound for convex-faced polyhedra.

| Result | Applicable geometric hypothesis | Limitation here |
| --- | --- | --- |
| DiBiase's small-vertex result, as stated in [1] | Convex polyhedron with at most six **vertices** | It is not a theorem about six faces. |
| Dome unfolding [2,3] | Convex polyhedron with a face sharing an edge with every other face | A cube has an opposite face, so it is not a dome. |
| Prismoid unfolding [1,2] | Two convex polygons in parallel planes, with corresponding sides parallel | Prism or cube **incidence alone** does not impose these geometric conditions. |
| Degree-three leaf truncation [3, Theorem 1] | A nonoverlapping unfolding with the empty-sector property, and truncation of a degree-three leaf of its cut tree | An arbitrary vertex truncation of an arbitrary net is not covered. |

The first item is stated explicitly in the introduction of the refereed
CCCG 2013 paper [1], and in Demaine's lecture notes [4, PDF p. 7]. Both
attribute it to Julie DiBiase, *Polytope Unfolding*, undergraduate thesis,
Smith College, 1990. The original thesis was not retrieved in this audit.
A later dissertation [5, Section 4.4.5.1] describes the result for simplicial
polyhedra. That is a narrower statement, not a proof that the broader
published statement is false. An argument relying on [1] should identify
this as an imported literature result, rather than an independently
reconstructed proof of all polygon-faced cases.

For example, a convex combinatorial cube whose two opposite facets lie in
parallel planes is a prismoid: each lateral facet intersects the two parallel
planes in parallel sides. The same observation applies to a convex
combinatorial pentagonal prism when its pentagonal facets are parallel.
An affine or projective normalization cannot supply this hypothesis for
edge-unfolding purposes: it generally changes the face metrics.

There is also a specific obstruction to a tempting limiting argument.
If an uncut edge shrinks to length zero, the limiting layout may retain only
a vertex connection between two pieces. That does not produce an
edge-connected net. The limiting construction in [3, Section 4] expressly
requires the shrinking edges to be cut. Consequently a limiting dome or a
limiting pair of leaf truncations does not close a new incidence without
checking this issue.

## 2. A rigorous paired-star reduction for a convex cube

Use the following labels and face cycles:

\[
  0132,\quad 0154,\quad 0264,\quad
  4576,\quad 2376,\quad 1375.
\]

The opposite vertices are \(p=0\) and \(q=7\). The three faces at each
vertex form a disk. Their common boundary is the six-edge cycle

\[
  1\mathbin{-}3\mathbin{-}2\mathbin{-}6
    \mathbin{-}4\mathbin{-}5\mathbin{-}1.
\]

**Lemma 1 (a three-face star unfolds).** At a convex cubic vertex, cutting
any one of its three incident edges unfolds the three incident convex faces
without overlap of their interiors.

**Proof.** Each face lies in the closed angular wedge determined by its two
edges at the vertex, since it is convex. In the development the three
wedges occur consecutively. Their positive angles sum to at most
\(2\pi\), the total face angle at a convex vertex. The interiors of the
wedges are disjoint, and so are the interiors of the faces. This also covers
the equality case; boundary contacts do not affect the conclusion. \(\square\)

Call a boundary edge *supported by the star* if one of these three
developments places the entire star in the closed half-plane bounded by
that edge and containing its incident face.

**Lemma 2 (common supported edge suffices).** If the stars of \(p\) and
\(q\) support a common boundary edge, the cube has a nonoverlapping
edge-unfolding.

**Proof.** Place their supported copies of this edge together, with the two
half-planes opposite. Lemma 1 gives nonoverlap within each star, and the
half-planes give nonoverlap between the stars. Each star retains two
internal face adjacencies. The common edge joins the two resulting
three-face paths, giving a tree of five retained adjacencies on all six
faces. Thus this is an edge-connected unfolding of the entire surface.
\(\square\)

For this fixed opposite pair, there are exactly
\(3\cdot3\cdot6=54\) choices of the two cuts and the joining boundary
edge. Lemma 2 is a sufficient condition on this finite family, not a
universal existence assertion.

**Unproved compatibility statement.** For every convex realization of
these cube faces, the two stars have a commonly supported boundary edge.

Neither Lemma 1 nor Lemma 2 proves that statement. In particular, a lower
bound of four supported edges per star has not been proved and cannot be
used as a counting argument. Numerical testing of the compatibility
statement is not used as a proof here.

There is a related exact distance reduction. If \(C\) is the common
boundary of these stars, their apex-to-apex intrinsic distance satisfies

\[
 d_{\partial P}(p,q)
   =\min_{x\in C}\bigl(|p-x|+|x-q|\bigr).
\]

Indeed, every surface path from \(p\) to \(q\) meets \(C\), and its two
parts have lengths at least the corresponding Euclidean distances.
Conversely, every \(x\in C\) belongs to a face at each apex. The two
segments \(px,xq\) therefore lie in those convex faces and realize the
displayed broken-line length. Compactness of \(C\) gives the minimum.
This proof only uses the two-star cover and face convexity. It does not
establish a supported-edge choice for an unfolding.

## 3. Exact support inequalities for one three-quadrilateral star

The following reduction contains no assumptions about support or overlap.
It expresses support by explicit affine inequalities in actual planar
developments.

Put the star apex at \(o=0\), with neighbors \(a,b,c\), and write its
three convex faces as

\[
 (0,a,d,b),\qquad(0,a,e,c),\qquad(0,b,f,c).
\]

For a nonflat cubic corner, \(a,b,c\) are linearly independent. Planarity
and strict convexity give unique coefficients

\[
 d=s a+t b,\qquad e=u a+v c,\qquad f=w b+r c,
\]

with

\[
 s,t,u,v,w,r>0,\qquad s+t>1,\quad u+v>1,\quad w+r>1.
\]

For example, the four strict turns of the planar quadrilateral
\((0,a,s a+t b,b)\), after dividing by the consistently signed area
\(\det(a,b)\), are \(t,s+t-1,s,1\). This proves both the necessity and
sufficiency of its displayed conditions.

Fix the first quadrilateral in the plane. Let \(L\) be the affine
functional whose zero line is \(ad\), normalized by \(L(0)=1\). Then

\[
 L(a)=L(d)=0,\qquad L(b)=B:=\frac{s+t-1}{t}>0.
\]

The supported side of \(ad\) is exactly \(L\ge0\). Define

\[
 E:=\frac{u+v-1}{v}>0,
 \qquad
 F:=\frac{w+r-1-wB}{r},
 \qquad H:=\max(0,F).
\]

Unfold the second face across \(0a\), opposite to the first face, and call
its image of \(c\) \(c_a\). Unfold the third face across \(0b\) in the
same way, and call its image \(c_b\). Starting with this third face, unfold
the second across \(0c_b\); call its new image of \(a\) \(a_*\).
Starting with the face containing \(c_a\), unfold the third across
\(0c_a\); call its new image of \(b\) \(b_*\). Each placement is the
ordinary opposite-side rigid development across the indicated hinge.

**Lemma 3 (complete support test).** Edge \(ad\) is supported by the
three-face star if and only if at least one row of the following table
holds:

| Cut edge | Necessary and sufficient inequalities |
| --- | --- |
| \(0c\) | \(L(c_a)\ge E\) and \(L(c_b)\ge H\) |
| \(0a\) | \(L(c_b)\ge H\), \(L(a_*)\ge0\), and \(uL(a_*)+vL(c_b)\ge u+v-1\) |
| \(0b\) | \(L(c_a)\ge E\), \(L(b_*)\ge0\), and \(wL(b_*)+rL(c_a)\ge w+r-1\) |

**Proof.** Rigid planar development preserves each affine relation inside
a face. For the cut \(0c\), the other vertices are
\(c_a,c_b,e_a=u a+v c_a,f_b=w b+r c_b\). Consequently

\[
 L(e_a)=vL(c_a)-(u+v-1),\qquad
 L(f_b)=wB+rL(c_b)-(w+r-1).
\]

Their nonnegativity, together with that of \(c_a,c_b\), is exactly the
first row. The first face already lies in \(L\ge0\). In the cut \(0a\)
layout, replace \(e_a\) by \(u a_*+v c_b\) and include \(a_*\);
this gives the second row. The cut \(0b\) layout similarly replaces
\(f_b\) by \(w b_*+r c_a\), giving the third row. Checking vertices
suffices, since all three faces are convex. These are all three possible
star cuts. \(\square\)

All four affine values can also be written directly from the corner's
lengths and angles. Put
\(\ell_a=|a|,\ell_b=|b|,\ell_c=|c|\),
\(\alpha=\angle(a,b),\beta=\angle(b,c),\gamma=\angle(c,a)\),
and \(\sigma=\alpha+\beta+\gamma\). Normalize
\(a=\ell_a(1,0)\) and
\(b=\ell_b(\cos\alpha,\sin\alpha)\). Then

\[
 L(x,y)=1-\frac{x}{\ell_a}+k y,
 \qquad
 k=\frac{(B-1)/\ell_b+\cos\alpha/\ell_a}{\sin\alpha},
\]

and the required points are exactly

\[
 \begin{aligned}
 c_a&=\ell_c(\cos\gamma,-\sin\gamma),&
 c_b&=\ell_c(\cos(\alpha+\beta),\sin(\alpha+\beta)),\\
 a_*&=\ell_a(\cos\sigma,\sin\sigma),&
 b_*&=\ell_b(\cos(\alpha-\sigma),\sin(\alpha-\sigma)).
 \end{aligned}
\]

These formulas follow by adding the successive face angles in each fan;
\(0<\alpha,\beta,\gamma<\pi\) makes their definition nondegenerate.

This test applies to any boundary edge after relabeling. Its missing global
step is to show that the support tests for the two opposite stars must
succeed on the same edge. The opposite star is geometrically coupled to
the first: its apex is the intersection of the planes \((a,d,e)\),
\((b,d,f)\), and \((c,e,f)\). Treating those two stars as independent
arbitrary patches would discard essential cube geometry. No compatibility
inequality establishing the required common success has been proved.

## References

1. E. D. Demaine, M. L. Demaine, and R. Uehara,
   [*Zipper Unfolding of Domes and Prismoids*](https://cccg.ca/proceedings/2013/papers/paper_10.pdf),
   CCCG 2013, pp. 43–48. Introduction and definition of prismoids.
2. J. O'Rourke,
   [*Unfolding Polyhedra*](https://www.science.smith.edu/~jorourke/Papers/PolyUnf0.pdf),
   2008. Sections on prismoids and domes.
3. A. Benton and J. O'Rourke,
   [*Unfolding Polyhedra via Cut-Tree Truncation*](https://www.science.smith.edu/~jorourke/Papers/trunc.pdf),
   CCCG 2007. Theorem 1 and Sections 4–6.
4. E. D. Demaine,
   [MIT 6.849, Lecture 14](https://courses.csail.mit.edu/6.849/fall20/lectures/L14.pdf),
   Fall 2020 materials, PDF p. 7, “Solved special classes.”
5. A. M. Hartkopf,
   [*Mathematical Science Communication: a Study and a Case Study*](https://refubium.fu-berlin.de/bitstream/fub188/28703/4/Dissertation_Hartkopf_online.pdf),
   2020, Section 4.4.5.1, “First Steps – DiBiase.” This is a secondary
   description of the thesis, not its original proof.
