# Vertex and edge count minima for vertex ununfoldability

Research draft, 9 December 2026. This note records the complete proof
architecture, geometric residual arguments, and exact finite certificates.
Lean components have since been added for the finite support reductions and
geometric ingredients. The unconditional minimum theorem remains unformalized;
see the [exact Lean status](lean-formalization.md).

## 1. The sharp minima

The objects are finite embedded polyhedral spheres whose vertex-edge graphs
are simple and 3-connected. Each specified original face is a positive-area
simple planar polygon. Concave faces and marked flat corners are permitted.
Different cells meet only in their prescribed common cell. Original faces
remain intact in an unfolding. Connections may be retained at original
vertices or edges, and the connections at each original vertex must be
noncrossing. Face interiors must be disjoint; boundary contacts are allowed.

This is the topologically convex class used throughout the repository. It
does not assert geometric convexity, and the minimum example has concave faces.

**Theorem.** Every polyhedron in this class with at most nine vertices admits
a vertex unfolding. Consequently the minimum numbers of vertices, edges,
and faces of a vertex-ununfoldable polyhedron are

\[
\boxed{V_{\min}=10,\qquad E_{\min}=15,\qquad F_{\min}=7.}
\]

All three minima are attained by the same existing example, with

\[
(V,E,F)=(10,15,7).
\]

The lower bound is computer-assisted: an exhaustive incidence certificate
and exact support tables reduce the geometry to 29 explicit residual models,
all resolved by the pen-and-paper arguments below and in the companion notes.
Independent standard-library checkers verify the finite coverage and every
completion table. The geometric arguments have also received a separate
internal audit. This is a complete research draft, not a Lean-checked proof
or a claim of external peer review.

The existing [ten-vertex construction](seven-faces.md) gives the upper
bounds. The [six-face positive theorem](minimum-faces.md) gives the
face lower bound. Once the new nine-vertex theorem is proved, the degree bound
\(2E\ge3V\) gives \(E\ge15\), proving the two new sharp minima.

**Corollary.** Every vertex-ununfoldable polyhedron with seven faces or with
fifteen edges has exactly ten vertices, fifteen edges, and seven faces, and
every vertex has degree three. For \(F=7\), Euler's formula gives \(E=V+5\),
so \(3V\le2V+10\) forces \(V\le10\); the theorem gives the reverse bound.
For \(E=15\), the same degree inequality gives \(V\le10\). Equality in
the degree sum then forces every degree to be three.

## 2. Finite reduction

Write \(V,E,F\) for the numbers of vertices, edges, and faces. Euler's formula
and face-edge counting give

\[
V-E+F=2,
\qquad
\sum_f (|f|-3)=2E-3F=3V-6-E.
\tag{1}
\]

The earlier results in
[the six-face theorem](minimum-faces.md) and
[the two exceptional faces theorem](lower-bounds.md) handle \(F\le6\)
and at most two nontriangular faces, respectively. All \(V\le6\) are also
handled in [the small-vertex theorem](small-cases.md).

A remaining counterexample with \(V\le9\) must therefore satisfy

\[
F\ge7,
\qquad E\ge V+5,
\qquad 3V-6-E\ge3.
\tag{2}
\]

This leaves precisely the following ranges. The last column counts the
polyhedral incidence types after the two previously settled classes are
removed.

| Vertices | Edges | Faces | Incidence types |
|---:|---:|---:|---:|
| 7 | 12 | 7 | 5 |
| 8 | 13 | 7 | 11 |
| 8 | 14 | 8 | 36 |
| 8 | 15 | 9 | 47 |
| 9 | 14 | 7 | 8 |
| 9 | 15 | 8 | 74 |
| 9 | 16 | 9 | 286 |
| 9 | 17 | 10 | 560 |
| 9 | 18 | 11 | 506 |
| **Total** | | | **1,533** |

These are incidence types, not finitely sampled geometric realizations.
Each is subsequently treated for every possible geometry through its face
support models.

## 3. Exhaustion of the incidence types

The [catalogue proof](count-minima-catalogue.md) gives handwritten
classifications of the five seven-vertex cases and the eleven
eight-vertex/thirteen-edge cases. For the complete census it supplies an
explicit finite closure certificate.

Every simple 3-connected planar graph can be augmented, on its existing
vertices, to a spherical triangulation. All spherical triangulations of a
fixed vertex count are connected by diagonal flips, up to relabeling
(Wagner's theorem). Starting from one triangulation at each order, it is
therefore sufficient to give a finite list closed under every legal flip.
The certificate does so for orders seven, eight, and nine.

From those triangulations, delete edges while preserving 3-connectivity.
No desired graph is missed: if a triangulation contains a target graph,
deleting its other edges in any order always leaves that 3-connected target
as a spanning subgraph. The certificate includes a target representative
and an explicit vertex permutation for every eligible edge deletion.

The independent standard-library checker verifies:

- the spherical embeddings and 3-connectivity of all 2,893 intermediate graphs;
- all 873 required flip witnesses;
- all 19,719 required deletion witnesses;
- every stated vertex permutation;
- exact coverage of the 1,533 candidate records after the filters in (2).

Pairwise nonisomorphism is unnecessary for exhaustion: extra representatives
could increase the work, but could not invalidate the lower bound. The checker
does not trust graph hashes or an external graph catalogue.

Wagner's theorem is explicitly stated as Theorem 1 in
[Alboul and van Damme, *On Flips in Polyhedral Surfaces*](https://ris.utwente.nl/ws/portalfiles/portal/25287300/On_Flips_In_Polyhedral_Surfaces.pdf).
The [original bibliographic record](https://geodesic.mathdoc.fr/item/JDM_1936__46_146109/)
is K. Wagner, *Bemerkungen zum Vierfarbenproblem*, Jahresbericht der Deutschen
Mathematiker-Vereinigung **46** (1936), 26–32.

## 4. A support graph gives an unfolding

Distinct vertices \(a,b\) of a face are a **strict support pair** if a
nonconstant affine functional on its plane has unique minimum at \(a\) and unique maximum at
\(b\). They are a **weak support pair** if the same extrema need not be
unique. The same nonconstancy requirement applies to a weak pair. The width
is positive because the face has positive area.

Choose one support pair in every original face. Regard it as an edge labeled
by that face, drawn as an auxiliary arc through its interior. The arc is
combinatorial; it need not be a straight diagonal, and introduces no cut
through an input face. Because there is one arc per face, the resulting
multigraph is embedded on the original surface.

**Support graph lemma.** If this multigraph is connected on its used vertices
and has zero or two odd-degree vertices, the original faces admit a vertex
unfolding. Weak support pairs suffice for disjoint interiors.

**Proof.** At every even vertex pair consecutive halfedges in cyclic order;
at the two odd vertices leave one halfedge unpaired. These local pairings
are noncrossing and split the edge set into circuits and at most one open
trail. If two trail components meet a vertex, choose consecutive halfedges
\(h,k\) belonging to different components. If their current partners are
\(h',k'\), replace the two pairs by \(hk,h'k'\). The components merge and
the new pairing is noncrossing: a chord crossing \(h'k'\) would have crossed
one of the old two chords. If one chosen halfedge is an unpaired endpoint,
join it to the other and transfer the unpaired endpoint to the latter's
old partner. Connectedness permits these mergers until a single noncrossing
Euler trail or circuit remains. Break a circuit at one transition.

Reading its edges as faces gives a path through every face exactly once,
possibly using distinct copies of an original vertex at repeated visits.
Rotate each face so that a support functional for its entry and exit ports
increases horizontally. Put successive faces in successive vertical support
strips, translating to identify their common hinge. Positive widths separate
all interiors, and the local noncrossing pairings make the connections
topologically valid. With strict pairs, each shared support line meets the
two faces only at their selected hinge. With weak pairs, additional boundary
contacts are possible and permitted. \(\square\)

Thus it suffices to list a trail using one permissible pair in every face.
The particular listed trail need not itself have noncrossing transitions;
it certifies the connected graph and parity, and the preceding switching
argument supplies a noncrossing trail on the same selected pairs.

## 5. Exhaustive conservative face models

For a face with \(k\) cyclically ordered vertices use the following models.

1. For every three-element subset, a model in which these are the **actual**
   convex-hull vertices. All three pairs are available. Every other face
   vertex is nonextreme in the global convex hull.
2. For every four-element cyclic subset \((a,b,c,d)\), a model permitting
   just \(ac\) and \(bd\). These four vertices are exposed, but the model
   makes no assertion that other vertices are nonextreme.

A triangle needs one model. Quadrilaterals, pentagons, and hexagons need,
respectively,

\[
\binom43+\binom44=5,
\qquad \binom53+\binom54=15,
\qquad \binom63+\binom64=35.
\tag{3}
\]

The two heptagonal-face incidence types in the census use
\(\binom73+\binom74=70\) models. No residual case requires a weak-hull
refinement beyond a hexagon.

**Completeness lemma.** Every positive-area simple polygon has at least one
of these models with all its listed pairs strictly supported.

**Proof.** If its actual hull is triangular, use that triangle. Otherwise
form the strict antipodal graph on its actual hull vertices. Every vertex
has an incident edge by choosing a generic functional in its open normal
cone. No vertex meets every edge: choose a functional taking opposite signs
on its two incident hull-edge vectors, then perturb it generically, so that
this vertex is neither extreme.

A graph without two disjoint edges is a star or a triangle with isolated
vertices. Since there are at least four nonisolated hull vertices and no
common center, there are two disjoint support pairs. They must cross in
cyclic order. For otherwise write them as \(ab,cd\), where \(a,b,c,d\)
occur cyclically, and let

\[
\lambda a+(1-\lambda)c=\mu b+(1-\mu)d,
\qquad 0<\lambda,\mu<1.
\]

A functional with unique minimum \(a\) and maximum \(b\), normalized to
zero and one, implies \(\mu<1-\lambda\). A functional with unique minimum
\(c\) and maximum \(d\) implies \(1-\mu<\lambda\), a contradiction.
The two pairs are therefore the diagonals of a four-vertex subset, giving
the second model. \(\square\)

## 6. Two elementary geometric exclusions

**Global hull exclusion.** An embedded three-dimensional polyhedral sphere
has at least four convex-hull vertices. A vertex nonextreme in one face is
nonextreme in the global hull, by the same convex combination. Consequently
an assignment excluding more than \(V-4\) distinct global vertices is
impossible.

**Shared-edge corner exclusion.** Two faces sharing an edge cannot both
have interior angle at least \(\pi\) at the same endpoint. The ray extending
their common edge backward beyond that endpoint would belong locally to
both faces, in addition to their prescribed common edge. This contradicts
the embedded cell intersection condition. At a cubic vertex every pair of
incident faces shares an edge, so at most one incident face can have such
a corner.

In an actual triangular-hull model, an omitted vertex whose two boundary
neighbors are hull vertices has angle at least \(\pi\). The segment between
those neighbors is a hull side, and the intervening vertex is on or inside
the hull triangle. Thus these exclusions can be read directly from a model
assignment, including the equality case of a flat corner.

The main finite checker uses only the global-hull exclusion and the cubic
special case. The stronger shared-edge form is used in the short residual
proofs.

## 7. What the finite support certificate establishes

Across the 1,533 incidence types, the conservative models in Section 5 give
**1,604,625 assignments**. The certificate lists **120,859 support trails**,
each valid for an explicitly specified Cartesian product of face-model
sets. For every trail the independent checker verifies its incidences,
that each face occurs exactly once, that successive pairs meet, and that
the listed model sets are exactly those permitting its selected pair.

It then enumerates every model assignment using exact finite sets. Each
assignment is either covered by such a trail, excluded by Section 6, or
listed explicitly as a residual. There are **29 residual assignments on
13 incidence types**. No floating-point calculation, random sampling, SAT
solver, or unchecked search assertion enters this verification.

| Incidence type | Residual conservative models |
|---|---:|
| V9E14_002 | 2 |
| V9E14_003 | 5 |
| V9E14_004 | 5 |
| V9E14_005 | 6 |
| V9E14_006 | 3 |
| V9E14_008 | 1 |
| V9E15_009 | 1 |
| V9E15_010 | 1 |
| V9E15_011 | 1 |
| V9E15_033 | 1 |
| V9E15_057 | 1 |
| V9E15_059 | 1 |
| V9E15_068 | 1 |

In particular every eight-vertex type is settled by the finite support
certificate. Together with the earlier results, this already proves
\(V_{\min}\ge9\). It also proves \(E_{\min}\ge14\), since
\(2E\ge3V\).

## 8. Refining four selected ports to an actual weak hull model

The second conservative model intentionally discards information. For the
few residuals involving it, retain the actual hull vertex set \(H\), of
size \(h\ge4\), and refine its available weak pairs as follows.

Perturb the strictly convex hull polygon slightly so that no two hull edges
are parallel, while preserving the two originally strict pairs. As a
supporting direction turns through a half-turn, the unordered pair of
unique extrema changes at exactly \(h\) events. Each unordered strict pair
occurs on a single interval of directions modulo \(\pi\): it is the
intersection of the two corresponding open normal-cone intervals after
reversing one direction. It therefore gives \(h\) distinct
antipodal pairs, covering every hull vertex. Two disjoint pairs cross, by
the argument in Section 5. Take a sequence of such perturbations tending
to the original polygon, pass to a subsequence with the same finite pair
set, and take supporting-direction limits. Every selected pair becomes a
valid weak pair for the original face. The two originally strict pairs
are retained.

It therefore suffices to enumerate every \(h\)-edge graph on the cyclic
hull vertices with no isolated vertices and with every two disjoint edges
crossing. This is a finite description, with no realizability assumption
needed. The counts for \(h=3,4,5,6\) are \(1,4,11,26\). For every possible
actual hull subset containing the four selected ports, the certificate
includes all such graphs containing the two originally selected pairs.
Vertices omitted from this **actual** hull are now known globally
nonextreme.

The refined finite tables settle every residual whose actual hull has at
least five vertices. Four specific residual groups with actual hull four
are excluded because at most three global hull vertices remain. The other
actual triangle/quad hull cases are addressed geometrically in the next
section. This refinement is needed only for the displayed residuals, not
for the bulk enumeration.

## 9. Geometric residual proofs

The [geometric supplement](count-minima-residuals.md) proves
the residual cases by supporting-plane coplanarity, forced weak pairs at
hull-side vertices, and the shared-edge corner exclusion. Its three-pentagon
configuration is independently audited in
[the geometric audit](count-minima-audit.md).

The [lower-bound note](count-minima-lower-tables.md) gives the hand certificates
for seven vertices and eight vertices/thirteen edges, the three-plane
argument for V9E15_009, and the flat-inclusive notch exclusions for
V9E15_010 and V9E15_011. Section 5 of the geometric supplement settles
V9E15_033, V9E15_057, V9E15_059, and V9E15_068. The independent audit
checks the delicate plane, corner, and flat-limit arguments.

A geometric proof sometimes forces one of several additional weak pairs.
For each possible pair the certificate gives an explicit support trail.
Thus the disjunction is sufficient; no choice of the unknown geometry is
made by the checker. Cases ruled impossible are identified as exclusions,
not as failed unfolding searches.

The final residual checker expands all 29 conservative residuals into
**140 actual-hull/weak-pair assignments**. These split exhaustively into:

| Resolution | Refined assignments |
|---|---:|
| Explicit support trail | 84 |
| Fewer than four possible global hull vertices | 16 |
| Three-pentagon notch impossibility | 10 |
| Shared-edge reflex/flat collision | 13 |
| A proved additional weak-pair disjunction | 17 |
| **Total** | **140** |
| **Unresolved** | **0** |

The last row of substantive cases uses 27 verified completion trails, covering
every alternative in its geometric disjunctions. Together with Section 7,
this treats every realization of every incidence type in Section 2.
The theorem and corollary in Section 1 follow.

## 10. Reproducibility and limits

The finite certificates and their independent checkers are in `data/vertex/minima/` and `scripts/vertex/minima/`.
The complete replay, from the repository root, is:

```bash
python scripts/vertex/minima/verify_minima.py
```

Its principal component commands are:

```bash
python scripts/vertex/minima/minima_graph_verify_certificate.py
python scripts/vertex/minima/minima_graph_verify_dual7.py
python scripts/vertex/minima/minima_verify_support_certificate.py
python scripts/vertex/minima/minima_verify_residual_certificate.py
```

These use Python's standard library only. Discovery scripts may use external
graph and optimization packages, but they are not needed to replay the
certificates. Large JSON certificates may be distributed as deterministic
gzip files; the verifiers accept these without an extra dependency.

This is a computer-assisted finite classification combined with geometric
proofs. The full geometric theorem is not yet a Lean-checked result, although
substantial components are now formalized in
[the vertex library](lean-formalization.md). The existing ten-vertex obstruction
and the earlier small-face/exceptional-face theorems remain mathematical
dependencies. The edge-unfolding manuscript and its formalization are not
altered by this extension.
