# Every convex-faced sphere with at most eight faces vertex-unfolds

## Result and proof level

**Theorem.** Every embedded, topologically convex polyhedral sphere with
at most eight convex original faces has a vertex unfolding preserving
every original polygon. Flat corners and coplanar neighboring faces are
permitted. The solid need not be geometrically convex.

This is an **exact computer-assisted extension** of the separate
[seven-face pen-and-paper theorem](convex-faced-seven-faces.md).
The geometry, treatment of degeneracies, contraction argument, and
fourteen-type incidence classification are proved mathematically. The
remaining finite coverage is certified by **163 explicit face paths**
covering **21,583,641 conservative support-model assignments**. The
independent checker uses only integer and finite-set operations.

The seven-face theorem remains available as a complete hand proof. This
eight-face extension is not presented as having the same short manual
coverage argument. No numerical sampling, floating-point geometry, Lean
compilation, or external graph catalogue is a proof premise.

Consequently, a convex-faced vertex obstruction in this topological class
would require **at least nine original faces**. Its existence remains open.

## 1. Complete geometric support models

For a cyclic list of `n` points on the boundary of a positive-area convex
polygon, the [support-model theorem](convex-support-models.md) supplies
a graph on the `n` corner labels with these properties:

1. It has exactly `n` edges and every label occurs.
2. Disjoint edges have alternating endpoints in the boundary order.
3. Every edge is a positive-width weak support pair of the whole polygon.

The theorem includes flat corners and consecutive repeated copies of a
corner. Its proof first rotates the supporting direction around a generic
strictly convex polygon. The `n` distinct edge-normal events give exactly
`n` support pairs. Disjoint pairs must alternate, by the crossing-diagonal
inequality. For a degenerate boundary list, an explicit strictly convex
approximation and compact unit support directions give the weak limit.
Positive area keeps every selected pair's width positive.

We conservatively permit every spanning `n`-edge graph satisfying the
alternation condition, whether or not it is geometrically realizable.
Their exact counts are:

| Face labels | 3 | 4 | 5 | 6 | 7 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Models | 1 | 4 | 11 | 26 | 57 |

These are finite combinatorial domains, not coordinate samples. Their
enumeration is particularly simple: list all `n`-subsets of the edges
of the complete graph on `n` cyclic labels, retain the spanning sets,
and check alternation for each disjoint pair.

## 2. Complete the dual, without subdividing original faces

Add noncrossing diagonals to the original planar dual until it is a
triangulation on the same eight vertices. The resulting primal map is
cubic, has twelve virtual vertices and eighteen edges, and retains the
same eight face labels.

Give each virtual vertex the coordinates of the original vertex it
replaces. Each face remains its original polygon, with consecutive
repeated corner labels. The support-model theorem applies to these lists.

After obtaining a supporting trail, identify the virtual labels again.
The [contraction theorem](convex-support-and-contraction.md) preserves
connectedness and at most two odd vertices in the selected support graph.
Positive-width pairs prevent loops. Drawing its one auxiliary arc per
original face and choosing a noncrossing Euler trail on the original
surface yields legal original-vertex connections. The auxiliary dual
diagonals are never cuts through a geometric face.

## 3. Exactly fourteen cubic incidences are needed

The [elementary eight-vertex classification](eight-face-dual-classification.md)
prints all fourteen dual triangulations and an exhaustive proof using
twenty operation rows:

- Removing a degree-three vertex gives one of the five seven-vertex
  triangulations. Sixteen face-orbit rows describe every way to stack
  it back, giving twelve target types.
- If the minimum degree is four, the average degree `9/2` forces a
  degree-four vertex. Removing it and inserting a missing link diagonal
  again gives a seven-vertex triangulation. Only four eligible edge-orbit
  rows can restore minimum degree four; these give the other two types.

Every relabeling is printed. Degree sequences distinguish all targets
except one pair, distinguished by the common-neighbor counts of their
degree-three vertices. Thus the argument proves exhaustiveness rather
than merely exhibiting fourteen maps.

## 4. The finite statement and its certificate

**Certificate statement.** For each of these fourteen cubic incidences
and every assignment of a model from Section 1 to each face, one of the
listed paths visits all eight faces exactly once. Its seven hinge labels
are distinct. The two hinges on every internal face form an edge of its
assigned model; the two terminal faces use arbitrary boundary ports.

The [complete printed tables](convex-faced-eight-face-tables.md) show all
face cycles and all 163 paths. The
[JSON certificate](../../../data/vertex/convex_faced_eight_face_certificate.json)
contains the same data, together with the dual triangle lists and counts.

| Cubic type | Conservative assignments | Paths |
| --- | ---: | ---: |
| T1 | 831,744 | 1 |
| T2 | 2,768,896 | 5 |
| T3 | 1,043,328 | 8 |
| T4 | 717,288 | 6 |
| T5 | 2,214,784 | 6 |
| T6 | 1,213,872 | 8 |
| T7 | 1,903,616 | 8 |
| T8 | 773,344 | 6 |
| T9 | 1,308,736 | 6 |
| T10 | 1,308,736 | 17 |
| T11 | 1,522,664 | 34 |
| T12 | 3,748,096 | 11 |
| T13 | 1,771,561 | 25 |
| T14 | 456,976 | 22 |
| **Total** | **21,583,641** | **163** |

### Independent exact verification

The [standalone checker](../../../scripts/vertex/convex_faced_eight_faces.py)
imports no discovery search, graph library, or repository helper. It
independently enumerates every allowed support model, verifies the sphere
links and dual cycles, checks nonisomorphism, and verifies every hinge
and support-pair condition.

Coverage is an exact finite partition. Start with all certificate paths.
At the first face, branch over every permitted model and retain precisely
the paths compatible with that model. Repeat for the next face. Two
branches are merged only when their remaining path sets are identical.
A branch ends successfully as soon as one remaining path accepts all
remaining models; an empty path set would return an explicit uncovered
prefix. Every branch succeeds for the supplied certificate.

This algorithm verifies a fixed cover; it does not search for a layout
or infer a universal statement from successful numerical trials.

## 5. Assemble the original-face unfolding

Choose a guaranteed support model independently for each actual convex
face list. The certificate gives a supporting path. Complete the two
terminal ports by choosing vertices on their opposite supporting lines.
The selected pairs then form a connected support graph with zero or two
odd vertices. Contract virtual labels and choose its noncrossing Euler
trail as in Section 2.

Rotate the individual original faces so their selected support
functionals increase horizontally, and place them in successive strips
of positive width. Translations identify the selected original hinge
vertices. The open strips are disjoint, so face interiors do not overlap.
The retained connections are connected and noncrossing. Flat boundary
contacts are allowed and do not count as additional hinges.

This proves the eight-face case. The separate hand theorem handles all
smaller face counts. \(\square\)

## Reproduction and resulting bounds

From the repository root:

```sh
python scripts/vertex/eight_vertex_classification.py
python scripts/vertex/convex_faced_eight_faces.py
```

The second check ends with:

```text
PASS: 14 distinct maps, 21,583,641 assignments, 163 paths; every path has seven distinct hinges.
```

The first verifies all sixteen complete face orbits, four complete
eligible edge orbits, twenty relabelings, and fourteen distinct target
invariants. Both checks were replayed independently of discovery.

The new face bound is `F >= 9`. Combining it with the separate existing
[nine-vertex theorem](count-minima.md) gives

\[
\boxed{V\ge10,\qquad E\ge17,\qquad F\ge9}
\]

for any hypothetical convex-faced vertex-ununfoldable polyhedron, using
`E=V+F-2`. No example attaining these bounds is claimed. The face theorem
does not use the earlier nine-vertex computational classification; only
the combined vertex and edge bounds inherit that dependency.
