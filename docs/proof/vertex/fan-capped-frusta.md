# Fan-capped polygonal frusta always vertex-unfold

The proposed thin, nonconvex star-polygon frusta do not yield a convex-faced
vertex-ununfoldable example when both caps are triangulated from interior
fan centers. The following explicit certificate applies to every size and
all admissible dimensions, not only the tested samples.

## Statement

Let the lower and upper polygonal rims lie in two distinct parallel planes,
with vertices `U_i` and `V_i` in corresponding cyclic order, `0≤i<n`.
Suppose the intact lateral faces are convex planar quadrilaterals

\[
Q_i=(U_i,U_{i+1},V_{i+1},V_i).
\]

Suppose the lower cap is the nonoverlapping fan of triangles
`B_i=(O,U_i,U_{i+1})`, and the upper cap is the nonoverlapping fan
`T_i=(P,V_i,V_{i+1})`. All triangles are nondegenerate. The two cap
polygons may be nonconvex; their fan centers are original vertices of the
surface. Assume the assembled surface is an eligible embedded sphere.

Then the surface has a nonoverlapping original-face vertex unfolding.

Homothetic frusta over any star-shaped polygon, with their caps triangulated
from its homothety center, satisfy these hypotheses whenever the lateral
quadrilaterals are nondegenerate. Neither a large radial aspect ratio nor
a tiny height changes the argument.

## Three-edge support paths

For every `i`, select these three support pairs:

\[
\begin{array}{c|c}
\text{Face}&\text{Support pair}\\\hline
B_i&\{O,U_i\}\\
Q_i&\{U_i,V_i\}\\
T_i&\{V_i,P\}.
\end{array}
\]

The triangle pairs are strictly supported. The lateral pair is weakly
supported by the two parallel cap lines in the plane of `Q_i`: a height
functional is minimized along its lower edge and maximized along its
upper edge. The supporting width is positive because the cap planes are
distinct.

The selected graph consists of `n` parallel three-edge paths

\[
O-U_i-V_i-P.
\]

Every rim vertex has degree two. The two center degrees are both `n`, so
the graph is connected and has either zero or two odd vertices.

## An explicit noncrossing order

Traverse these paths in index order, reversing every other one:

- For even `i`, traverse `B_i,Q_i,T_i`, from `O` to `P`.
- For odd `i`, traverse `T_i,Q_i,B_i`, from `P` to `O`.

Consecutive paths join at the appropriate cap-center copy. Every original
face occurs exactly once. Place the faces in this order in consecutive
positive-width strips, using their selected entry and exit support pairs.
Their interiors are therefore disjoint.

At each rim vertex there is only one selected transition. At `O` and `P`,
the successive transitions join consecutive indexed fan triangles. Such
pairs do not interlace in the original cyclic link. If `n` is even, the
last exit and the first entry have the same original label `O`; leave
them as separate copies rather than closing the planar strip chain.

Thus the layout is connected through original vertex hinges, respects
the source cyclic order, and keeps every face intact. ∎

## Search consequence

The 24 sampled star-frustum realizations in `star_frustum_results.json`
all passed the full support-transversal filter. This theorem explains
those positive results and eliminates the entire fan-capped frustum family
from further counterexample search, including larger numbers of rim
vertices and more extreme parameter values.
