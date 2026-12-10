# A global obstruction criterion from certified hinge conflicts

This note gives sufficient tests for vertex ununfoldability of a fixed original-face polyhedron. They test all connected hinge patterns, not just supporting strips, face paths, or one prescribed unfolding tree. Sections 1–7 describe the selected-hinge relaxation. Section 8 strengthens it by enforcing every equality implied at a common original source vertex. No convex-faced counterexample is claimed by the note itself.

## 1. The complete finite hinge universe

Let the original faces be `F0,...,F(N−1)`. For every unordered pair of distinct faces `Fi,Fj` and every original vertex `v` incident to both, introduce a candidate hinge

\[
e=(i,j,v).
\]

If the faces share an edge, its two endpoints give two different candidates. At a vertex incident to many faces, include **all** face pairs, not merely consecutive pairs in the source rotation. Retained edge connections are covered as well: their planar endpoint images coincide, so either endpoint supplies a candidate vertex equality.

An actual vertex unfolding has a connected face-contact graph formed from its retained original connections. At a multiway retained vertex copy, all incident face-corner images coincide. Replace each such connection by any connected graph on its incident faces. A retained edge similarly provides a face-pair connection at an endpoint. The resulting graph is connected on all original faces. It contains a face-spanning tree, every edge of which belongs to the candidate hinge universe and satisfies its indicated vertex equality in the actual planar layout.

This argument does not require the tree to be a face path. A face can have several incident tree edges, several faces can meet at one retained vertex, and different tree edges can use the same original source vertex.

For the obstruction test below, **ignore source noncrossing restrictions entirely**. This enlarges the allowed class of selections. Therefore proving nonexistence in this relaxation also rules out every admissible noncrossing unfolding. It avoids a subtle misencoding: two crossed pair-edges drawn among four source face sectors do not invalidate an actual single four-face vertex junction. If selected-edge noncrossing constraints are added later, a separate canonical local spanning-forest argument is needed; one must not constrain every coincident face pair as if it were a separate retained connection.

## 2. Certified geometric conflicts

Two candidate hinges `e,f` are a certified conflict if there is no planar isometric placement of the faces involved in them satisfying both hinge equalities and having disjoint face interiors. The certification must cover **all rotations and both reflection classes**. Testing a finite set of orientations, or failing to find a supporting-strip placement, does not certify a conflict.

The most useful case is a three-face pattern

\[
e=(F,G,v),\qquad f=(F,H,w),
\]

with middle face `F` and two distinct leaves `G,H`. Every restriction of an actual full unfolding to these three faces is a feasible local placement. Hence an actual unfolding cannot realize both members of a certified conflict.

All remaining faces may be discarded when proving this implication. Extra connections, branches, and multiple faces at other hinges cannot repair a geometric impossibility already present in the three selected faces.

Two useful exact filters for convex faces are:

- If `v=w`, the three convex polygons can be hinged there without interior overlap exactly when their three corner angles sum to at most `2π`. Necessity is the angular measure around the common point; sufficiency places the complete convex polygons in consecutive corner sectors.
- If `v≠w` and the two middle-face ports are a positive-width weak support pair, **no three-face conflict is possible**, regardless of the two convex leaves and their specified hinge corners. Place the middle polygon in its supporting strip and the leaves in the two exterior half-planes.

Thus distinct-port conflicts must use a genuinely nonantipodal port pair of the middle face. That necessary condition alone is not a conflict certificate: the specified leaf geometry must still obstruct every placement.

A common-point certificate is especially convenient. If every placement of `G` avoiding `F` puts a point `p` strictly inside `G`, and every placement of `H` avoiding `F` puts the same `p` strictly inside `H`, the two hinges conflict. Placements already overlapping `F` are irrelevant. The universal leaf containment must be checked over the full allowed rotation arcs and both reflection classes. The [continuous leaf certificate](universal-leaf-certificate.md) proves and documents an exact checker for this condition.

## 3. Global theorem

Let `C` be any collection of correctly certified conflict pairs. Suppose there is **no connected selection of candidate hinges containing no pair from C**. Then the polyhedron is vertex-ununfoldable.

**Proof.** An unfolding would give the spanning tree from Section 1. Every selected hinge equality holds in that layout. Restricting to the faces in each conflict shows that the tree contains no forbidden pair. It is a connected conflict-free selection, contradicting the hypothesis. ∎

Equivalently, it is enough to rule out all conflict-free hinge spanning trees. Every connected conflict-free graph contains one, because deleting edges preserves conflict-freeness.

This is a sufficient obstruction criterion. A conflict-free spanning tree is only a surviving candidate: it need not have any nonoverlapping geometric placement. Therefore a feasible answer neither proves unfoldability nor disproves the possibility of a counterexample.

The theorem presupposes that the input is actually an embedded topologically convex polyhedral sphere with convex original faces. Planarity and convexity of the faces, valid incidences, nonintersection in three dimensions, and sphere topology require their own exact verification. The finite hinge computation cannot supply a missing spatial realization.

## 4. An exact CNF formulation

Give each candidate hinge `e` a Boolean variable `xe`. For every certified conflict `{e,f}`, include

\[
\neg x_e\lor\neg x_f.
\]

For every nonempty subset `A` of faces excluding a fixed root face, include the positive cut clause

\[
\bigvee_{e\text{ joins }A\text{ to its complement}}x_e.
\]

These clauses are satisfiable exactly when a connected conflict-free hinge graph exists. The cut clauses are exactly undirected connectivity; the negative clauses are exactly the supplied conflicts. At `N` faces there are `2^(N−1)−1` cut clauses. No numerical geometry enters this logical step.

A proof-producing SAT solver followed by a separately checked UNSAT certificate would give an exact finite obstruction proof, provided every input geometric conflict has also been proved. A solver's unsupported assertion of infeasibility is not such a certificate.

For a hand-checkable special case, partition the faces into `k` nonempty blocks. Connectivity needs at least `k−1` selected hinges crossing between blocks. If those crossing hinges can be covered by `k−2` conflict cliques, each contributes at most one selected hinge, a contradiction. Fractional clique covers give the same argument with rational weights: if every crossing hinge is covered with total weight at least one and the total clique weight is less than `k−1`, no connected selection exists. This can turn a discovered finite conflict obstruction into a short counting proof.

## 5. MILP discovery and exact witness replay

The accompanying [hinge_conflicts.py](../../../scripts/vertex/counterexample_search/global/hinge_conflicts.py) implements the same relaxation using SciPy's MILP solver. It includes every candidate hinge and imposes no source noncrossing restriction. This section describes its default mode; Section 8 describes the stronger transitive mode.

Its binary variables are `xe`. Each candidate has two nonnegative directed flow variables, each bounded by `(N−1)xe`. The root sends `N−1` units, and every other face receives one net unit. It also imposes

\[
\sum_e x_e=N-1,\qquad x_e+x_f\le1\quad(\{e,f\}\in C).
\]

Integral feasibility is equivalent to a conflict-free hinge spanning tree. A tree routes the required flows along its root paths. Conversely, a selected component not containing the root would have positive net flow demand and no incoming flow; hence the selected graph is connected. Its `N−1` edges make it a tree.

The floating-point solver is used only to propose a discrete selection. The module checks the returned hinge indices, every conflict, connectivity, and the tree edge count using integer and set operations. It returns the replayed spanning tree. It labels MILP infeasibility `solver_reports_infeasible_unproved` and sets `infeasibility_proved` to false. The sole immediate exact infeasibility case is a disconnected candidate incidence graph, for which it returns the empty-cut witness.

The module always returns the complete canonical finite instance and can export the exact cut-clause DIMACS CNF. Geometric conflict certificates are retained as metadata but are not checked by this module.

```python
import hinge_conflicts as hc

# Faces are cyclic lists of original vertex labels.
# A hinge reference is (face_index, face_index, original_vertex_label).
p = hc.build_problem(faces, certified_conflict_pairs)
r = hc.solve_problem(p, time_limit=30)
hc.write_cut_cnf(p, "candidate.cnf")
```

The implementation was checked on all eight conflict graphs on the three hinges of an abstract three-face cycle, against exhaustive Boolean evaluation of the exported CNF. Additional checks cover a multiway source vertex, parallel candidate hinges between an edge-adjacent face pair, and an abstract four-cycle conflict obstruction. These are tests of the finite encoding, not spatial polyhedron examples.

## 6. Exact semialgebraic fallback for a proposed local conflict

For a fixed finite set of convex faces and selected hinge equalities, unrestricted planar placement feasibility is semialgebraic. One convenient formulation avoids trigonometric variables entirely.

Give every face corner planar variables `p(F,i)`. Preserve all pairwise squared distances within each face. Since each face has a noncollinear triple, these equations force its corner list to be a Euclidean isometric copy, allowing both reflections and rotations. If the spatial vertices are rational, all required squared distances are rational.

For each selected hinge, equate the two indicated corner vectors. For each pair of distinct faces `F,G`, introduce a unit vector `n` and scalar `c` and impose

\[
\|n\|^2=1,\qquad
n\cdot p(F,i)\le c\quad\text{for every corner }i,\qquad
n\cdot p(G,j)\ge c\quad\text{for every corner }j.
\]

Because the faces are convex and have positive area, these inequalities are equivalent to their interiors being disjoint: they express a separating line, permitting boundary contact. All constraints are polynomial equations or inequalities with rational coefficients. One face can be fixed up to a global isometry to remove irrelevant motions.

Exact infeasibility of this formula proves the proposed local geometric conflict, without restricting the search to strips or sampled rotations. Feasibility only concerns the chosen geometric relaxation; source topology and the remaining polyhedron are separate. Practical proof mechanisms could use exact quantifier elimination, interval subdivision with certified boundaries, or an independently checkable algebraic infeasibility certificate. Floating-point failure alone is insufficient.

## 7. A rigorous small-relay principle

If a selected hinge path connects ports of two large faces through intermediate faces `H1,...,Ht`, then the distance between those two port images is at most

\[
\sum_{i=1}^t\operatorname{diam}(H_i).
\]

This follows by walking from one hinge point to the next through each intermediate face and applying the triangle inequality. It remains true when the full unfolding branches elsewhere.

A fixed infeasible three-face hinge pattern is stable under sufficiently small errors in its hinge equalities. Fix the middle polygon. The two leaf orientations lie in the compact orthogonal group; approximate hinge equality bounds their translations. If feasible placements existed with errors tending to zero, a convergent subsequence would give an exact feasible placement. Interior-disjointness is closed under this limit, contradicting infeasibility. Thus there is a positive displacement margin. An explicit common-point trap can supply a quantitative margin.

These observations allow small connector patches to transmit approximate forbidden hinge patterns. They do not make arbitrary refinements small: a connector face adjacent to a long original edge has diameter at least that edge's length, and subdividing it into many faces does not necessarily reduce the total relay budget. A successful construction must control all possible connector routes and their available attachment ports.

## 8. Stronger mode: transitive original-corner equalities

The selected-hinge relaxation can miss a forced geometric contact. If faces `A` and `B` each meet a third face `W` at the same unfolded copy of the same original vertex `v`, their own corners at `v` necessarily coincide. The implied hinge `(A,B,v)` may conflict with another connection of `A`, even though `(A,B,v)` was not selected as a spanning-tree edge.

### Necessary equality relation

Fix an actual unfolding. For every original vertex `v`, and every pair of original faces `Fi,Fj` incident to it, set `x(i,j,v)=1` exactly when their planar images of `v` coincide. At each source vertex this is an equivalence relation on the incident face corners. It is symmetric by the unordered variable convention, reflexive implicitly, and transitive:

\[
x(i,j,v)+x(j,k,v)-x(i,k,v)\le 1.
\]

For each unordered triple of incident faces, include all three choices of the inferred equality. A closed set of selected edges is therefore a disjoint union of cliques at each source vertex.

Every retained original connection belongs to these equivalence relations, so their union is connected on the faces. Retained edges supply equalities at their endpoints. Multiway junctions supply the complete clique on their coincident corners. Incidental coincidences may also be included: the local geometric certificates prohibit the equalities themselves, regardless of whether a contact was retained topologically.

Consequently, **if there is no connected, conflict-free, source-transitive selection, there is no vertex unfolding**. The conclusion remains valid while omitting all source noncrossing restrictions. No equality between corners from different original vertices is inferred by this model.

### Distinct leaves are essential

A three-face certificate for hinges `(F,G,v)` and `(F,H,w)` requires `F,G,H` to be three distinct face IDs. In particular, two hinges from `F` to the same face `G` at the endpoints of their common edge are not forbidden merely because both ports have a specified narrow type. They describe one leaf copy, not two overlapping copies. The finite module treats conflicts as certified input; the geometry or marking-to-conflict generator must enforce this distinction.

### Encoding and exact replay

Set `transitive=True` when building the problem:

```python
p = hc.build_problem(faces, certified_conflict_pairs, transitive=True)
r = hc.solve_problem(p, time_limit=30)
```

The flow connectivity constraints and conflict inequalities remain unchanged. The constraint `sum(x)=F-1` is removed: equality closure can force a clique containing cycles. The three inequalities above are added for every incident face triple at every source vertex. Their Boolean form is `not xij or not xjk or xik`.

The independent exact replay unions the endpoints of every selected hinge, separately for each source vertex, and checks that every pair lying in the resulting component is also selected. It then checks all supplied conflicts and global face connectivity. This disjoint-set verification does not depend on the MILP's arithmetic or its triangle constraints.

Success is labeled `exact_closed_relaxation_witness`. The authoritative witness is `selected_indices` / `selected_hinges`, with its full `exact_replay`. An extracted `tree_indices` list is only an auxiliary connectivity witness: deleting edges can destroy transitivity. The module explicitly flags that this auxiliary tree was not verified for transitivity. A closed feasible selection still does not prove a geometric unfolding.

The exact CNF exporter includes the closure clauses as well as all conflict and connectivity clauses. MILP infeasibility remains `solver_reports_infeasible_unproved`; a separately checked finite proof is needed before making an obstruction claim.

The same mode is available through the packaged script's command-line interface. From the repository root, with an input JSON containing `faces` and certified `conflicts`, run:

```sh
python scripts/vertex/counterexample_search/global/hinge_conflicts.py input.json --transitive --output result.json --cnf result.cnf
```

The solve step requires SciPy. Exact discrete replay and CNF construction do not use numerical optimization. The input geometric conflict certificates remain a separate proof premise in both interfaces.

### Checks and strict improvement over the old relaxation

The updated module was checked on 32 exhaustive instances obtained from all eight conflict graphs on three hinges, in both modes, for both a single-source triangle and a triangle with three different source labels. Complete CNF truth tables agreed with independent exact graph replay and the solver's feasible/infeasible outcomes. The original metric trapezoid fixture remained infeasible in both modes. Additional checks covered parallel hinges, the API override, and four faces at one source vertex: a connected closed witness correctly contains all six pair equalities, not just three tree edges.

An abstract four-face fixture demonstrates the stronger model. Let `A,W,B` share source vertex `v`, and let only `A,C` share source vertex `w`. Supply the single conflict between `(A,B,v)` and `(A,C,w)`. The old relaxation accepts the tree `{(A,W,v),(W,B,v),(A,C,w)}`. In the stronger model, connectivity forces all three of `A,W,B` into one equality class at `v`, so `(A,B,v)` is forced; connectivity also forces `(A,C,w)`. The supplied conflict makes the stronger instance infeasible. This is an encoding example, not an asserted spatial polyhedron.
