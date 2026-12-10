# Lean status of the vertex-count minimum

## Draft checkpoint

All current Lean source work has been preserved on PR #3. This is an
**uncompiled Lean draft**: the present continuation does not run Lean, Lake,
builds, or CI. Source-level proof scripts and finite certificate literals are
available for review, but successful elaboration and kernel verification are
not claimed. The commands at the end are instructions for a later verification
pass, not checks performed for this checkpoint.

The branch now contains Lean proofs of the finite support reductions and
substantial geometric ingredients. **It does not yet contain an unconditional
Lean theorem that every embedded polyhedral sphere with at most nine vertices
admits a vertex unfolding.** The mathematical research proof and the completed
Lean declarations must be distinguished.

The existing Palomar package still selects the two edge-obstruction theorems.
No vertex-minimum statement has been substituted for either statement, and no
new vertex Palomar solution is claimed.

## Latest continuation

Six new modules connect previously separate proof components:

1. `AntipodalCrossing` constructs normalized affine support maps from actual
   strict pairs and proves the geometric diagonal-intersection contradiction.
   `CyclicSupport` uses this to reduce model alternation to the geometric
   boundary/hull-order condition.
2. `Minima.GeometricModel` selects model indices from actual planar face
   geometry, retaining each model's local hull omissions. Affine face charts
   transfer those inclusions to spatial coordinates. Injectivity and full
   affine span then rule out the actual `HullExcluded` predicate for the
   selected assignment.
3. `Minima.ResidualRealization` constructs reference heights from spatial
   subspaces, proves local coplanarity from actual triangle hulls, and derives
   the `033`, `057`, and `068` coefficient alternatives from explicit spatial
   equations. Zero coefficients supply actual weak support pairs, which are
   matched to stored completion witnesses and produce connected rigid
   placements.
4. `VertexCopies` proves that designated corner identifications form a
   matching, constructs their quotient, and proves that the checker records
   exactly these hinges. The quotient preserves original labels and each
   face's distinct corners. Its nontrivial classes inherit noninterlacing,
   and its corner-position map is constructed along with a connected rigid
   placement.
5. `Minima.GeometricPlacement` composes the input geometry, model selection,
   checked coverage, and vertex-copy construction in
   `checked_entry_geometric_vertexCopy_reduction`. Its conclusion is an
   actual connected placement **or** the precise cubic-corner/residual
   branch still requiring a geometric proof. The global-hull rejection is
   eliminated by the preceding geometric arguments.

These are source-level proof scripts, **not compiled or kernel-checked
results**. The public vertex entry point and all three relevant audit files
include the new modules. The audits were not executed. No finite certificate
data, existing edge statement, or Palomar statement was changed.

## Implemented components

| Component | Lean module | Exact content |
| --- | --- | --- |
| Numerical reduction | `Ununfoldability.Vertex.Minima.Counts` | The nine candidate count ranges; the edge lower bound and cubic equality consequences, with the vertex lower bound stated explicitly as a hypothesis. |
| Support strips | `Ununfoldability.Vertex.SupportStrip` | Rigid rotations and translations of intact planar regions, positive width from nonempty interior, coincident consecutive ports, disjoint actual interiors, and connectedness when the input regions are connected. |
| Trail-to-geometry bridge | `Ununfoldability.Vertex.TrailPlacement` | A checked trail is a bijection with the original faces and produces rigid planar placements when its selected pairs have actual supporting functionals. |
| Connected certificate realization | `Ununfoldability.Vertex.CertifiedPlacement` | Given actual supporting functionals, connected face regions, a positive face count, and explicit exclusion negations, checked noncrossing coverage constructs rigid placements with original-label hinges, pairwise disjoint interiors, and a connected union. |
| Exposure and antipodal pairs | `Ununfoldability.Vertex.ExposedVertices` | Extreme vertices of finite hulls are strictly exposed; generic perturbations give unique opposite extrema. |
| Conservative support geometry | `Ununfoldability.Vertex.SupportPairs`, `PlanarSupport`, `SupportCompleteness`, `PolygonSupport` | A finite planar vertex set with nonempty hull interior has either a triangular actual hull with all three strict pairs, or four distinct vertices giving two disjoint strict pairs. The support inequalities hold throughout the original convex hull. The cyclic polygon-boundary correspondence remains separate. |
| Weak support at flat hull-side points | `Ununfoldability.Vertex.HullSideSupport` | An actual point on a nondegenerate triangle's side has a nonzero, positive-width weak support pair with the opposite vertex, including the zero-barycentric-coefficient cases of the residual arguments. |
| Model-enumeration completeness | `Ununfoldability.Vertex.Minima.ModelCompleteness` | The subset enumeration contains exactly the subsequences of the requested size. Every labelled triangular hull gives an enumerated model with the exact omissions and supported pairs; a four-port witness in boundary order also occurs in the table. |
| Geometric model selection | `Ununfoldability.Vertex.Minima.GeometricModel` | Constructs actual supporting functionals, selects one admissible model index per original face, retains local hull inclusions, and transfers them through affine face charts. Together with distinct full-dimensional spatial coordinates, this derives the global-hull exclusion's negation. The polygon boundary-order input remains explicit. |
| Geometric crossing and cyclic support | `Ununfoldability.Vertex.AntipodalCrossing`, `CyclicSupport` | Actual antipodal functionals exclude both nonalternating pairings of four points with intersecting diagonals. The cyclic bridge isolates the remaining simple-polygon hull-order fact instead of assuming a supported model index. |
| Global hull exclusion | `Ununfoldability.Vertex.Minima.HullGeometry`, `HullCardinality`, `HullExclusion` | Local hull omissions are globally nonextreme; a full-dimensional finite spatial hull has at least four extreme points; the actual `HullExcluded` checker predicate is impossible under these geometric inputs. |
| Residual algebra | `Ununfoldability.Vertex.Minima.ResidualGeometry` | Finite strict-contraction maximum principle, notch-band height collapse, coplanarity, and the explicit affine-height alternatives used by the residual notes. |
| Spatial affine-height bridge | `Ununfoldability.Vertex.Minima.AffineHeight` | Full affine span and a nonconstant affine height imply a nonzero original or residual height. Actual finite barycentric point equations yield the scalar height equations, and finite hull membership supplies nonnegative coefficients. |
| Spatial residual completions | `Ununfoldability.Vertex.Minima.ResidualRealization` | Actual triangle-hull coplanarity and notch-band collapse; spatial equations for the `033`, `057`, and `068` flat-coefficient alternatives; zero coefficients and supporting planes yielding genuine weak pairs; and those pairs selecting checked completion trails with connected rigid placements. Case-specific point equations and strict coefficients remain explicit. |
| Incidence validation | `Ununfoldability.Vertex.Minima.Incidence` and generated incidence data | Bounded labels, simple face cycles, original boundary edges, edge multiplicities, degree identities, Euler identity, and proper combinatorial face intersections. This is not a proof of catalogue exhaustion. |
| Finite support certificates | `Ununfoldability.Vertex.Minima.Certificate` and generated support data | Every admissible assignment yields a valid support trail, an explicit hull/corner predicate, or a listed residual. |
| Noncrossing stored trails | `Ununfoldability.Vertex.Noncrossing`, `Minima.ResidualWitness` | Exact cyclic vertex-link checks and noninterlacing local transitions for the actual stored trails; the strengthened coverage theorems preserve this property for direct witnesses and every additional-pair completion. |
| Vertex-copy realization | `Ununfoldability.Vertex.VertexCopies` | The equivalence relation generated by designated corner hinges is exactly equality or one hinge. Its classes have at most two corners, preserve original labels, and embed each original face's corners injectively. Checker transitions are exactly quotient hinges; noninterlacing transfers to the quotient and rigid placements descend to its position map. Identifying whole-face gluing with surface cuts remains separate. |
| Composed geometric reduction | `Ununfoldability.Vertex.Minima.GeometricPlacement` | Given the explicit geometry of one checked catalogue entry, constructs a supported assignment and concludes a connected rigid vertex-copy placement or the remaining cubic-corner/residual branch. It does not assume model indices, support directions, or global-hull soundness, and it does not discard the unresolved cases. |
| Weak-hull residual certificates | `Ununfoldability.Vertex.Minima.ResidualCertificate` and generated residual data | Every enumerated refinement has a direct trail or one of the explicitly named geometric obligations; every listed additional-pair alternative supplies a valid completion trail. |

The source data comprise 1,533 candidate incidences and 1,604,625 conservative
support assignments. The original replay supplies 120,859 trails and leaves
29 conservative residual assignments, refined into 140 weak-hull cases.
The Lean exporter compresses coverage to 106,228 stored support trails and
479,733 decision-tree nodes, in 384 small modules. Its binary lookup tables
are independently checked against the original arrays before use. None of
these compression choices is trusted by the soundness proofs.

The exporter also converts trails to noncrossing local transitions while
preserving each original face's unordered support pair. The independent
source replay checks all 120,859 original trails; 59,809 needed this change.
Lean checks the resulting literals directly. It does not assume that the
conversion algorithm is correct.

## What the finite theorems actually say

The support theorem concludes the following disjunction for an admissible
assignment:

```text
HasSupportTrail
  or HullExcluded
  or CubicCornerExcluded
  or membership in the explicit residual list.
```

The residual theorem concludes:

```text
an actual support trail
  or HullExcluded
  or SharedCornerInput
  or NotchInput
  or HasAlternativeTrails.
```

These are precise finite predicates. In particular, `HasAlternativeTrails`
checks every candidate additional pair, but does not assert that one of those
pairs is geometrically available. `SharedCornerInput` and `NotchInput` record
incidences; they do not define a realization to be impossible.

`not_hullExcluded_of_local_hulls` is a geometric soundness theorem for one of
these predicates. The new
`exists_supported_assignment_not_hullExcluded_of_affine_charts` constructs its
local convex-hull inputs from geometric model selection and affine face
charts. It still exposes the boundary-order premise. The corner exclusions
and the derivation of every residual's particular geometric inputs remain
unfinished.

`flat_alternatives_connected_rigid_placement` now connects a proved
two-coefficient disjunction, actual triangular hull-port data, and the stored
completion witnesses to a connected layout. The three `v*_flat_alternative_of_spatial_relations`
theorems construct their height arguments from spatial data. They do not
derive all of those spatial equations from arbitrary embedded faces.

All proof data are ordinary Lean declarations. Python is used to export and
independently compare data, not as a premise of any Lean proof. The finite
proofs use kernel reduction; they do not use `native_decide` or an external
solver oracle. The mathematical modules do not introduce custom axioms or
admitted proofs.

## Remaining obligations for the full minimum theorem

1. **Represent every geometric input by a covered incidence.** Formalize the
   embedded-sphere model, its original polygonal faces, the graph/cell
   correspondence, and the incidence catalogue's exhaustion argument.
   Validating the records does not formalize Wagner's flip-connectivity
   theorem or triangulation completion. The earlier small-face and
   at-most-two-exceptional-face unfolding theorems are also mathematical
   dependencies that need Lean proofs.
2. **Derive the boundary-order property from simple polygons.** The
   geometric three-port/four-port dichotomy, actual support crossing
   contradiction, and model-index selection now have proof scripts. What
   remains is to show that the original boundary order of any simple
   polygon agrees with the order of its extreme points, so the required
   diagonal intersections follow. The full weak-support refinement and
   its boundary-chain facts must also be connected to actual polygons.
3. **Interpret the whole-face quotient as valid surface cuts.** The
   corner-copy quotient, exact checker/hinge correspondence, noninterlacing
   classes, and their planar placement now have proof scripts. The original
   surface's actual cyclic neighborhoods must still be identified with the
   checked vertex links, and the gluing of entire intact face disks must be
   related to valid cuts of that surface. The finite corner quotient alone
   does not prove this topological statement.
4. **Complete the residual realization bridges.** Derive the explicit
   case-specific barycentric relations and strict coefficient inequalities
   from each actual residual geometry, and prove the corner/shared-edge
   exclusions. The new spatial theorems construct the reference heights,
   establish local coplanarity from two actual triangular hull inclusions,
   and connect vanishing coefficients to real support completions. Still
   required are the strict boundary-derived coefficient inequalities, the
   `057` notch relation, the complete reference-plane identification in
   `033`, and the association of every residual-table branch with these
   geometric inputs. No branch is discharged merely by naming a scalar
   lemma or assuming the desired unfolding conclusion.
5. **Formalize the matching upper example.** The ten-vertex, fifteen-edge,
   seven-face construction and its obstruction are still mathematical proofs
   in the vertex supplements. They are needed to conclude equality of all
   three geometric minima.

None of these remaining results is inserted as an axiom, an assumed
`Soundness` field, or a conclusion hidden in a definition of a polyhedron.

## Reproduction

Use the repository's pinned Lean 4.36.0 and Mathlib commit.

```sh
lake exe cache get
lake build Ununfoldability.Vertex
lake env lean scripts/AuditVertex.lean
python3 scripts/vertex/minima/export_lean_certificate.py --check
python3 scripts/vertex/minima/export_lean_incidence.py --check
python3 -S scripts/vertex/minima/noncrossing_trails.py
python3 -S scripts/vertex/minima/verify_minima.py
```

The axiom audit covers every declaration in the vertex modules, including
private proof bodies, and permits only `propext`, `Classical.choice`, and
`Quot.sound`. The Python replay remains useful as an independent comparison
with the original research certificate.

For machines where parallel compilation would use too much memory, the
optional driver below compiles the same Lean sources one at a time. It can
resume only when source, dependency, toolchain, and compiled-artifact hashes
still match its previous successful run. Its logs are not proof premises.

```sh
lake env python3 scripts/vertex/minima/check_lean.py
```
