# A uniform convex port gadget, with geometric realization limits

This note strengthens the exact trapezoid gadget. It does not construct a
closed vertex-ununfoldable sphere. The new ingredients are a whole guarded
port segment, a strictly convex multiport perturbation, and a nested
heterogeneous family which retains the same obstruction.

## 1. Every point of the short base is a guarded port

For m≥4 let

\[
K_m=\operatorname{conv}\{(-1,0),(1,0),(m+1,1),(-m-1,1)\},
\qquad E=[-1,1]\times\{0\},\qquad p=(0,-2/3).
\]

The established exact endpoint theorem says that a copy of K_m attached
at either endpoint of E to either endpoint of the middle polygon's E,
with disjoint interiors, contains p strictly. Rotations and reflections are
both included.

**Guarded-segment theorem.** The same conclusion holds when either attached
port is any point of E, including a flat marked point in its relative
interior.

**Proof.** Fix first a middle endpoint a. If the leaf port b is interior
to E, its tangent cone is the upper half-plane. At the two endpoints of
E the leaf's tangent cones are contained in this half-plane. Therefore,
if a rigid placement with interior port b avoids the middle polygon, the
same orthogonal transformation with either leaf endpoint placed at a also
avoids it: the corresponding tangent-sector interiors are disjoint.
For convex polygons sharing a point, disjoint open tangent cones imply
disjoint polygon interiors.

Write the leaf placement as x↦a+U(x−b), with U orthogonal. Its inverse
image of p is b+U⁻¹(p−a), affine in b. The endpoint theorem puts both
endpoint values strictly inside K_m. Convexity of its interior puts every
intermediate value strictly inside as well. This proves the claim for
arbitrary leaf ports and endpoint middle ports.

Now let a be an interior middle port. Its tangent cone is the upper
half-plane. Any avoiding leaf sector also avoids the smaller middle
tangent sectors at both endpoints of E. The result just proved therefore
applies with the same U and b at both middle endpoints. The inverse image
b+U⁻¹(p−a) is affine in a, so convexity again gives the claim throughout
E. ∎

Thus a middle copy cannot be connected to two distinct leaf copies through
any two guarded ports, even if the two ports are the same marked vertex.
Every avoiding leaf contains the same interior point p.

## 2. Strictly convex multiport versions

Choose k≥2 distinct x-coordinates −1=x₁<⋯<x_k=1. Replace E by the convex
lower chain

\[
z_i(\varepsilon)=\bigl(x_i,\varepsilon(x_i^2-1)\bigr),
\qquad i=1,\ldots,k,
\]

and retain the two upper vertices (−m−1,1),(m+1,1). For sufficiently small
ε>0 this is a strictly convex (k+2)-gon P_{m,k,ε}. All k lower-chain
vertices are designated narrow ports.

**Perturbation theorem.** For every fixed finite port list and m≥4, there
is ε₀>0 such that the same point p lies strictly in every avoiding leaf
copy attached at any designated narrow ports, whenever 0<ε<ε₀.

If this failed, choose ε_j→0 and offending placements. There are finitely
many ordered port pairs and two orientation types, and the orthogonal group
is compact. A subsequence therefore has fixed port labels and convergent
orthogonal transformations. The placements converge to an avoiding
flat-chain placement of K_m: an interior intersection in the limit would
persist in sufficiently close polygons. Section 1 puts p strictly inside
the limiting leaf, so p is inside all sufficiently close leaves, a
contradiction. ∎

This is an existence theorem for a robust rational-coordinate family: once
ε₀ exists, a positive rational ε<ε₀ may be chosen. It is not yet an
explicit certified numerical ε bound. The flat marked versions need no
perturbation or numerical bound.

## 3. Heterogeneous widths preserve the obstruction

All K_M with M≥m contain K_m and have the same short base E. More generally,
with the fixed lower chain of Section 2, every P_{M,k,ε}, M≥m, contains
P_{m,k,ε} and has the same narrow-port coordinates.

**Nested-family theorem.** Copies of any two members of this nested family
obey the same guarded-port conclusion, with the common point p associated
with the middle face's coordinate frame.

Indeed, an avoiding placement of the larger two polygons also gives an
avoiding placement of their two seed copies P_{m,k,ε}, keeping the
attached ports and orthogonal transformations unchanged. The seed leaf
contains p, so the larger leaf does as well. ∎

Consequently the global port constraint does not require congruent faces.
The flare parameters M may vary arbitrarily above the seed parameter,
while the narrow chain and height stay fixed.

## 4. A necessary condition for any global unfolding

Consider a collection of these guarded faces in a larger surface. Join two
guarded faces in an auxiliary graph if their designated narrow corners
coincide in a retained original vertex class. A retained common edge counts
through any narrow endpoints it retains.

**Matching constraint.** This graph has maximum degree one in every
nonoverlapping unfolding.

Otherwise some middle face has two distinct narrow-corner neighbors. The
guarded-port theorem puts its fixed point p strictly in both neighboring
face interiors. This includes branching through a single corner and a
retained edge accompanied by another narrow connection.

One may obtain a generous combinatorial relaxation by allowing every
connection involving a wide corner or a nongadget face for free, then
asking whether a matching of narrow–narrow contacts can connect the
resulting components. Failure would be a genuine global obstruction.
Success is inconclusive: free connections at one original vertex may
transitively identify additional narrow corners, and global geometry and
noncrossing have not yet been imposed.

## 5. Why a sphere of one congruent guarded shape cannot work

Take one strictly convex P_{m,k,ε} with ε sufficiently small that every
narrow corner is greater than 2π/3. Its narrow-chain edges are shorter
than its two equal legs L, and its wide edge has length B>L. These three
length classes are distinct. Each wide corner has incident edge lengths
(L,B). A narrow endpoint has lengths (short,L), and a narrow interior
corner has two short incident edges.

Suppose every original face of an embedded sphere were congruent to this
polygon. A degree-three vertex cannot contain a wide corner: the B edge
forces a second wide corner in the adjacent face, and the third face would
need a corner with incident lengths (L,L), which the shape has nowhere.
Thus a degree-three vertex would have three narrow corners, whose angle
sum exceeds 2π. That is impossible at a degree-three vertex, because the
three corner angles are the pairwise spherical distances between its
three incident edge directions and have sum at most 2π.

Every vertex would therefore have degree at least four, while every face
has at least four sides. Then 2E≥4V and 2E≥4F imply V−E+F≤0,
contradicting the sphere's Euler characteristic 2.

This rules out the all-congruent closed construction, including the curved
multiport version. Additional face types or heterogeneous widths are
essential for this route.

## 6. Width variation does permit a convex degree-three patch

The preceding congruent-shape obstruction disappears for the nested
heterogeneous family. This can be checked explicitly with three unperturbed
trapezoids, all still in the uniform m≥4 guarded family.

Put

\[
m=321/80,\quad M=399/40,\quad B=2m+2=401/40,
\quad M^2+1=B^2.
\]

Take v=0 and

\[
a=(-B,0,0),\qquad b=(-m,-1,0),\qquad
w=\left(\frac{798}{401},\frac{321}{8020},
\frac{\sqrt{2456959}}{8020}\right).
\]

Then |w|=2, |a|=B=\sqrt{M²+1}, |b|=\sqrt{m²+1}, and

\[
a\cdot w=-2M,\qquad b\cdot w=-2m.
\]

The three face cycles are

\[
\begin{aligned}
F&=(v,a,b+(2/B)a,b),\\
H&=(v,w,b+(m+1)w,b),\\
G&=(v,a,a+(M+1)w,w).
\end{aligned}
\]

F,H are congruent to K_m, and G is congruent to K_M. Their shared edges
are va,vb,vw. The first is a wide-edge/leg identification, the second a
leg/leg identification, and the third a narrow-base identification. The
nonshared vertices are positive linear combinations of the corresponding
two edge vectors. Thus all three polygons lie on different boundary
sectors of the pointed trihedral cone generated by a,b,w; they meet only
in their intended common edges.

The corner at v has one wide and two narrow corners. Its total angle is
2π−arctan(1/M)<2π. This is a realizable local patch, not a closed sphere
and not an unfolding obstruction. It shows why the global search should
not discard degree-three vertices with one wide corner when heterogeneous
widths are allowed.

## 7. A signed-ray parity filter for realizability

Consider a vertex of degree d in an embedded polyhedral surface with
convex faces. Write its incident unit edge directions in cyclic order as
r₀,…,r_{d−1}, with r_d=r₀. The corner angle α_i is the spherical
distance between r_i and r_{i+1}. Label each corner N or W, and define

\[
\varepsilon_i=
\begin{cases}
\pi-\alpha_i,&\text{if corner }i\text{ is labeled N},\\
\alpha_i,&\text{if corner }i\text{ is labeled W}.
\end{cases}
\]

**Parity lemma.** If the number of N corners is odd, then

\[
\pi\le\sum_{i=0}^{d-1}\varepsilon_i.
\]

**Proof.** Let ν_i count the N corners preceding i, and put
t_i=(−1)^{ν_i}r_i. Consecutive signed rays have spherical distance
ε_i: an N step reverses one of the two original rays, changing its
distance from α_i to π−α_i. A W step preserves the distance. If the
total N count is odd, t_d=−t₀. The spherical triangle inequality along
t₀,…,t_d therefore gives π≤Σ ε_i. ∎

For an actual positive-base trapezoid K_{a,M}, M≥4, its two narrow
corners have deficits π−α=arctan(1/M), and its wide corners have
angle α=arctan(1/M). Flat marked narrow-base corners have deficit zero.
Thus every such corner has ε_i≤δ₀=arctan(1/4). Since

\[
12\arctan(1/4)<\pi,
\]

**a vertex of degree at most twelve consisting entirely of these actual
guard corners must have an even number of narrow corners.** In
particular, a degree-four vertex with three narrow and one wide corner
cannot be realized, even though a mere check of the total corner-angle
sum would not detect the obstruction.

The inequality is exact: arctan(1/4)<π/12 because
1/4<tan(π/12)=2−√3.

This filter has several scope restrictions:

- Arbitrary helper faces are not automatically W corners with a small
  error. Their actual corner angles, or proved bounds for those angles,
  must enter the displayed sum.
- Strictly curving the narrow chain can change endpoint deficits. Apply
  the degree-twelve conclusion only after checking the actual bounds
  ε_i≤δ₀; it is not automatic for every perturbed seed with M=4.
- At a=0 the two narrow endpoints merge into a triangular apex whose
  deficit is 2 arctan(1/M). That apex needs its larger error bound.
  For example, the uniform bound ε_i≤2δ₀ yields the even-N conclusion
  only through degree six, unless more precise cornerwise bounds are used.

This is a necessary local geometric condition, not an unfolding criterion.
It should be imposed before an abstract contact-map infeasibility result
is treated as a candidate for metric realization.

## 8. Outstanding global requirement

No proper spherical contact complex has yet been exhibited for which the
matching constraint prevents every connected admissible hinge pattern.
An abstract infeasibility certificate must precede metric realization;
absence of a strip path remains insufficient. The main unresolved issue
is that one contiguous narrow arc per face may leave enough wide routes
for topology to guarantee a connected matching-compatible pattern.
