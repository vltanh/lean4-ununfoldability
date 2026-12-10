# Geometry of the twelve-vertex, eight-face construction

This is a pen-and-paper construction. No Lean formalization or computation is
needed for the geometric assertions below.

![The complete polyhedron and a central detail.](../../figures/vertex_counterexample.png)

The right panel clips the outer arms to a viewing window. Its cut edges are
view boundaries, not additional edges or faces of the polyhedron.

## Coordinates and faces

For signs `σ,τ ∈ {−1,+1}`, define

\[
\begin{aligned}
G_\tau&=(0,48\tau,8), &K_\sigma&=(48\sigma,0,-8),\\
A_{\sigma\tau}&=(3\sigma,5\tau,2),
&E_{\sigma\tau}&=(5\sigma,3\tau,-2).
\end{aligned}
\]

These are twelve distinct integer-coordinate vertices. The eight polygonal
faces have the following boundary cycles; the cycles specify boundaries rather
than a common choice of outward orientation.

| Face | Boundary cycle | Number |
| --- | --- | --- |
| `Qσ` | `G+, G−, Eσ−, Aσ−, Aσ+, Eσ+` | Two hexagons |
| `Rτ` | `K−, K+, A+τ, E+τ, E−τ, A−τ` | Two hexagons |
| `Tτ` | `Gτ, E+τ, E−τ` | Two triangles |
| `Sσ` | `Kσ, Aσ+, Aσ−` | Two triangles |

Their respective supporting planes are

\[
\begin{array}{ll}
Q_\sigma:\ z=8-2\sigma x,&
R_\tau:\ z=2\tau y-8,\\
T_\tau:\ 9z=2\tau y-24,&
S_\sigma:\ 9z=24-2\sigma x.
\end{array}
\]

The four hexagons are concave; their notches must remain intact faces.

## Realization as a union of two tetrahedra

Let

\[
\begin{aligned}
U&=\left\{(x,y,z):\frac{2|y|-24}{9}\le z\le8-2|x|\right\},\\
V&=\left\{(x,y,z):-8+2|y|\le z\le\frac{24-2|x|}{9}\right\}.
\end{aligned}
\]

Each absolute-value expression represents two linear inequalities. The two
sets are bounded tetrahedra, with

\[
\begin{aligned}
U&=\operatorname{conv}\left\{G_+,G_-,
   (16/3,0,-8/3),(-16/3,0,-8/3)\right\},\\
V&=\operatorname{conv}\left\{K_+,K_-,
   (0,16/3,8/3),(0,-16/3,8/3)\right\}.
\end{aligned}
\]

The polyhedron is the boundary of `U ∪ V`. The four auxiliary tetrahedron
vertices with thirds in their coordinates lie inside the other tetrahedron;
they are not vertices of the final boundary.

### The exposed hexagon `Q+`

The upper-right face of `U` lies in `z=8−2x`, with

\[
x\ge0,\qquad |y|\le48-9x.
\]

On this face, membership in `V` is equivalent to

\[
x\ge3,\qquad |y|\le8-x.
\]

Indeed, the upper inequality for `V` gives `x≥3`, and its lower inequality
gives `|y|≤8−x`. The intersection boundary meets `x=3` at `y=±5`, giving
`A++` and `A+−`. Its lines `|y|=8−x` meet the original triangle's sides
`|y|=48−9x` at `x=5, |y|=3`, giving `E++` and `E+−`.

Removing the part interior to `V` therefore leaves exactly the simple hexagon

\[
G_+,G_-,E_{+-},A_{+-},A_{++},E_{++}.
\]

This is a genuine concave face of the boundary, not two triangular faces or a
polygon with a hole. Reflection in `x=0` gives `Q−`.

### The exposed triangle `T+`

The upper-end face of `U` lies in `9z=2y−24`, with

\[
0\le y\le48,\qquad |x|\le\frac{48-y}{9}.
\]

On this face, the lower inequality for `V` is equivalent to `y≤3`; its upper
inequality is equivalent to `y+|x|≤24`. When `0≤y≤3`, the original triangle
satisfies the stronger bound

\[
y+|x|\le\frac{48+8y}{9}\le8<24.
\]

Thus the portion with `y≤3` is inside `V`, while the portion with `y>3` is
outside `V`. The exposed part is precisely the triangle

\[
T_+=G_+E_{++}E_{-+}.
\]

Reflection in `y=0` gives `T−`. Finally, the isometry

\[
(x,y,z)\longmapsto(y,x,-z)
\]

exchanges `U` and `V`, carries `Qσ` to `Rσ` and `Tτ` to `Sτ`, and carries
`Aστ` to `Eτσ`. This proves the complete eight-face boundary description.

## Embedded sphere and topological convexity

The origin lies strictly inside both tetrahedra. On every ray from the origin,
the union occupies the interval from zero to the larger of the two tetrahedral
exit distances. These exit distances are positive continuous functions of the
ray direction. Their maximum is also positive and continuous. Radial projection
therefore identifies the boundary of `U ∪ V` with a sphere. In particular, the
listed surface is embedded and bounds a star-shaped solid.

The face incidences can be read directly from the cycles:

- `Q+` and `Q−` share `G+G−`; `R+` and `R−` share `K+K−`.
- `Qσ` and `Rτ` share the edge `AστEστ`.
- `Qσ` and `Sσ` share `Aσ+Aσ−`.
- `Rτ` and `Tτ` share `E+τE−τ`.
- `Qσ` and `Tτ` share `GτEστ`.
- `Rτ` and `Sσ` share `KσAστ`.

There are eighteen distinct edges, each incident to exactly two faces. Every
vertex has degree three. Every pair of faces intersects in an edge or is
disjoint; there are no additional intersections because the exposed-face
description comes from the boundary of the union.

The four hexagons are pairwise adjacent. Each of the four triangular faces
meets three of those hexagons and omits a different fourth one. This is exactly
the face-incidence structure of a **truncated tetrahedron**. Truncating all four
vertices of a convex tetrahedron supplies a convex realization of the same
incidence structure. Hence the construction is topologically convex, with

\[
\boxed{V=12,\qquad E=18,\qquad F=8.}
\]

## The color cut used by the obstruction proof

Color `Q+,Q−,T+,T−` light and `R+,R−,S+,S−` dark. A connection between the
two colors can occur only at one of the eight mixed vertices `Aστ,Eστ`.

At `Aστ`, the incident faces are `Qσ,Rτ,Sσ`. At `Eστ`, they are
`Rτ,Qσ,Tτ`. All eight situations are equivalent by the displayed symmetries.
Consequently the vertex-ununfoldability proof needs only two pairwise
obstructions at `A++`: `Q+` against `S+`, and `Q+` against `R+`.

For the triangle obstruction, the smaller notch angle `δ` of `Q+` and the
triangle angle `β` of `S+` satisfy

\[
\cos\delta=\frac1{\sqrt6},\qquad
\cos\beta=\frac1{\sqrt{86}}.
\]

Both are acute, so `β>δ`. The actual reflex angle of `Q+` is `2π−δ`;
the two face angles sum to more than `2π` and cannot be hinged without overlap.
The remaining hexagon-pair obstruction is a uniform planar argument allowing
every rotation and both reflection choices; it is supplied in the main proof.

## A continuous family

The integer example is a uniformly scaled member (`L=18`, scale `8/3`) of

\[
\begin{aligned}
U_L&=\{ -1+4|y|/L\le z\le3-2|x|\},\\
V_L&=\{ -3+2|y|\le z\le1-4|x|/L\}.
\end{aligned}
\]

For `L>6`, set

\[
a=\frac L{L-2},\qquad b=3-a,\qquad h=b-a.
\]

The boundary has the same twelve-vertex, eight-face incidence structure, with

\[
G_\tau=(0,\tau L,3),\quad K_\sigma=(\sigma L,0,-3),\quad
A_{\sigma\tau}=(\sigma a,\tau b,h),\quad
E_{\sigma\tau}=(\sigma b,\tau a,-h).
\]

The planar obstruction's simple sufficient inequalities hold for every
`L≥16`. One such inequality is

\[
\frac{L-6}{2}>4a,
\]

equivalent to `L²−16L+12>0`, which holds throughout that range. Thus the
construction is not dependent on a single exceptional choice of coordinates.
