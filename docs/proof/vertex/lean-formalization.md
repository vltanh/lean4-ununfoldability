# Lean status of the vertex-count minimum

## Draft checkpoint

The complete local formalization has been preserved on PR #3. This is an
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
| Global hull exclusion | `Ununfoldability.Vertex.Minima.HullGeometry`, `HullCardinality`, `HullExclusion` | Local hull omissions are globally nonextreme; a full-dimensional finite spatial hull has at least four extreme points; the actual `HullExcluded` checker predicate is impossible under these geometric inputs. |
| Residual algebra | `Ununfoldability.Vertex.Minima.ResidualGeometry` | Finite strict-contraction maximum principle, notch-band height collapse, coplanarity, and the explicit affine-height alternatives used by the residual notes. |
| Spatial affine-height bridge | `Ununfoldability.Vertex.Minima.AffineHeight` | Full affine span and a nonconstant affine height imply a nonzero original or residual height. Actual finite barycentric point equations yield the scalar height equations, and finite hull membership supplies nonnegative coefficients. |
| Incidence validation | `Ununfoldability.Vertex.Minima.Incidence` and generated incidence data | Bounded labels, simple face cycles, original boundary edges, edge multiplicities, degree identities, Euler identity, and proper combinatorial face intersections. This is not a proof of catalogue exhaustion. |
| Finite support certificates | `Ununfoldability.Vertex.Minima.Certificate` and generated support data | Every admissible assignment yields a valid support trail, an explicit hull/corner predicate, or a listed residual. |
| Noncrossing stored trails | `Ununfoldability.Vertex.Noncrossing`, `Minima.ResidualWitness` | Exact cyclic vertex-link checks and noninterlacing local transitions for the actual stored trails; the strengthened coverage theorems preserve this property for direct witnesses and every additional-pair completion. |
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

`not_hullExcluded_of_local_hulls` is a separate geometric soundness theorem for
one of these predicates. It uses injective spatial coordinates, full affine
span, and explicit local convex-hull inclusions. The other geometric cases
still need their full realization bridges.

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
2. **Relate actual simple polygons to the enumerated cyclic models.** The
   full geometric three-port/four-port support dichotomy is proved. The correspondence
   between polygon boundary order and hull order, the full weak-support
   refinement, and the required boundary-chain facts remain to be integrated.
3. **Prove the topological gluing step.** A planar support-trail placement is
   already constructed, and the stored trail's local noncrossing property
   is checked directly. For these finite cases a general Euler-switching
   theorem is therefore unnecessary. The correspondence between a realized
   surface's cyclic neighborhoods and the checked vertex links, and the
   interpretation as valid cuts and vertex copies on that surface, still
   need formalization.
4. **Complete the residual realization bridges.** Derive the explicit
   case-specific barycentric relations and strict coefficient inequalities
   from each actual residual geometry, and prove
   the corner/shared-edge exclusions. Zero hull-side coefficients now give
   actual weak pairs. Full affine span supplies the required nonzero-height
   disjunction once a suitable reference height is fixed. Each residual
   geometry must still be shown to satisfy its particular point relations.
   The scalar proofs and finite completion trails do not perform those
   identifications automatically.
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
