# Palomar preparation record

## Status

**This repository is an uncompiled Lean draft.** No Lean or Lake build,
Comparator run, independent-kernel check, CI run, registry submission, or
registration has been performed. The package structure is prepared against the
rules below; this document does not certify that the draft satisfies their
mathematical or mechanical checks.

The repository is private. The ordinary Palomar submission route requires a
public GitHub repository at an immutable commit. Repository visibility has not
been changed. Publishing or submitting the result is a separate decision for
the repository owner.

## Audited policy snapshot

The preparation audit was performed on 2026-12-09 against:

| Source | Fixed revision |
| --- | --- |
| [PalomarPolicy](https://github.com/PalomarRegistry/PalomarPolicy/tree/c01ec5db34b5b9be4a2ae9e610f3d2797665c1ec) | `c01ec5db34b5b9be4a2ae9e610f3d2797665c1ec` |
| [PalomarSubmission](https://github.com/PalomarRegistry/PalomarSubmission/tree/e54accd4d2753bddebc7a485cad6f6ca73ec6df5) | `e54accd4d2753bddebc7a485cad6f6ca73ec6df5` |

The controlling documents are the policy's
[CONTRIBUTING.md](https://github.com/PalomarRegistry/PalomarPolicy/blob/c01ec5db34b5b9be4a2ae9e610f3d2797665c1ec/CONTRIBUTING.md)
and
[docs/specification.md](https://github.com/PalomarRegistry/PalomarPolicy/blob/c01ec5db34b5b9be4a2ae9e610f3d2797665c1ec/docs/specification.md).
The live service is [palomar-registry.org](https://palomar-registry.org/).
These are dated preparation references, not a promise about later policy.

## Verified dependency selection

- Lean: `leanprover/lean4:v4.36.0`.
- Canonical Mathlib: `leanprover-community/mathlib4` at
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- This is the commit resolved by Mathlib's official `v4.36.0` tag.
- Its committed [lean-toolchain](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/lean-toolchain)
  was read and exactly matches the selected project toolchain.
- Its [lake-manifest.json](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/lake-manifest.json)
  supplied all eight transitive dependency URLs and commit pins. The project
  manifest adds Mathlib itself and marks its dependencies as inherited.

The project manifest was assembled from these inspected source records without
running Lake. It has not been regenerated or accepted by Lake. Its concrete
`rev` fields are fixed 40-character Git commits; upstream `inputRev` strings
are retained as provenance and are not floating dependency selections.

At the audited policy revision, the minimum supported Lean is
`v4.35.0-rc2`; `v4.36.0` also lies within Palomar's renderer support window.
Sources: [toolchains.json](https://github.com/PalomarRegistry/PalomarSubmission/blob/e54accd4d2753bddebc7a485cad6f6ca73ec6df5/toolchains.json)
and [verso-toolchains.json](https://github.com/PalomarRegistry/PalomarSubmission/blob/e54accd4d2753bddebc7a485cad6f6ca73ec6df5/verso-toolchains.json).

## Challenge and Solution contract

`comparator.json` selects the distinct modules `Challenge` and `Solution`
and these two declarations:

| Declaration | Statement of record |
| --- | --- |
| `Ununfoldability.edgeCounterexample` | `¬ RigidEdgeUnfoldable 1` |
| `Ununfoldability.family_edgeCounterexample` | For every real `r` with `0 < r` and `r ≤ 1`, `¬ RigidEdgeUnfoldable r` |

Both modules must provide the same public type for each declaration. These
statements quantify over free real coordinates for every face, subject to
prescribed squared edge lengths, shared hinge endpoints, and outward sides.
They do not assume the canonical coordinate formulas or any overlap fact.
The Solution's geometric uniqueness and root-induction bridge identify those
free placements with the canonical developments checked by the certificates.
The concave quadrilateral is kept as one intact face in both statements.

The Challenge is the small, auditable statement of record. It must contain
all project-specific definitions on which that statement depends. It may
import canonical Mathlib or Lean core, but **it must not import this project's
other modules, directly or transitively**. The Solution may use a larger
project-specific proof development. It must not obtain its proof from a
Challenge placeholder.

Deliberate statement holes in the Challenge are allowed by Comparator's
contract. Solution declarations and all of their proof dependencies must be
free of `sorryAx`, custom axioms, and `Lean.ofReduceBool`. This draft does not
use an external computation as a trusted proof oracle. In particular, an
exploratory Python calculation or a `native_decide` result is not a substitute
for a kernel-checkable proof.

The Comparator configuration permits only the three standard axioms:
`propext`, `Quot.sound`, and `Classical.choice`. This permission list is not
an assertion that a completed dependency audit has found exactly those axioms.
Such an audit has not been run.

Every regular Lean source must have a `module` header. Module documentation
belongs after the header. Declarations needed in another module must be public;
public interfaces need appropriate `public import` declarations, and definition
bodies that clients must unfold need the required exposure. Merely adding a
header does not establish module compatibility.

## Mechanical requirements relevant to this draft

| Requirement | Audited rule |
| --- | --- |
| Challenge size | At most 1,000 physical lines and 100 KiB |
| Challenge readability warning | More than 300 lines or 32 KiB |
| Every regular Lean source | Module system and at most 10,000 physical lines |
| Project configuration | Exactly one Lakefile; this project uses declarative TOML |
| Manifest | Required here because Mathlib is a direct Git dependency |
| Git dependencies | Public credential-free GitHub URLs and full commit pins |
| Submitted source | Ordinary Git objects; no source symlinks, Git LFS, or submodules |
| Comparator | Distinct modules, nonempty theorem list, standard permitted axioms only |
| Metadata | Valid UTF-8 v0.4 YAML with no duplicate or merge keys |
| License | One full recognized license text matching `project.license` |
| Submission | Public repository, full source commit, and one selected Comparator configuration |

The committed license is Apache-2.0. No custom terms are added. The required
metadata is in `formalization.yaml`, using the upstream
[formalization.yaml v0.4 standard](https://github.com/mathlib-initiative/formalization.yaml).
Palomar additionally requires a description, human authors and responsible
maintainers, mathematical sources with origin relationships, subject
classification, automation disclosure, and a truthful review status.

The metadata uses the supplied GitHub handle `vltanh`; it invents no legal
name, email, collaborator, author contact, or endorsement. Material AI work is
disclosed under `automation`, rather than listing an AI system as a human
author. The owner should confirm the attribution and responsibility statement
before any public submission.

## Mathematical claim and provenance

The precise external target is Conjecture 9 of Akitaya, Demaine, Eppstein,
Tachi, and Uehara,
[Ununfoldable polyhedra with 6 vertices or 6 faces](https://doi.org/10.1016/j.comgeo.2021.101857)
(2022). It concerns topologically convex polyhedra, a class that includes a
geometrically concave quadrangular pyramid. The proposed construction has a
concave base and does not establish a result about all geometrically convex
polyhedra.

MathWorld's [Net](https://mathworld.wolfram.com/Net.html) and
[Unfolding](https://mathworld.wolfram.com/Unfolding.html) entries motivated the
literature search. Neither entry itself supplies this exact minimum-size
conjecture. The informal construction preceded this Lean draft in a private
research conversation, so the metadata records a source-based formalization
of that conversation rather than claiming that the Lean file was the result's
first presentation. No priority or novelty determination is asserted.

The selected declarations, their definitions, and the informal account must be
reviewed together. The family consists of the physical vertices
`(x, sqrt(r)*y, sqrt(r)*z)` obtained from the five original coordinate triples,
for every real `0 < r ≤ 1`. Choosing `r = 1/n²` and uniformly scaling by `n`
recovers the stated longitudinal family for `n ≥ 1`. The finite certificate
uses closed rational cells to cover `[0,1]`; only positive parameters enter
the rigid geometric statement. Including zero in the arithmetic cover does
not assert that its degenerate physical surface is a polyhedron.

A general minimum over every polyhedron, arbitrary perturbation robustness,
and embeddedness of the physical surface are separate claims. The two selected
declarations do not establish them. Static matching of declaration names does
not discharge those mathematical obligations. The detailed model comparison
is recorded in [STATEMENT_FIDELITY.md](STATEMENT_FIDELITY.md).

## Checks deliberately deferred

The user explicitly requested no compilation or CI. Accordingly this draft
has no successful-build badge, fabricated log, generated Lean certificate,
registry identifier, or acceptance claim. The following remain outstanding:

1. Elaborate the complete Solution against the pinned environment and repair
   all Lean or API errors.
2. Measure the exact-rational kernel reductions: the draft has 578 separately
   checked cells containing 26,010 tree/cell rows, split across 19 data modules.
   Their runtime and memory use have not been tested. The partition limits
   each cell proof to 45 rows; it does not guarantee successful compilation.
3. Check the selected Challenge and Solution with Comparator and audit the
   proof's axiom dependencies.
4. Replay the proof with the registry's independent kernel checks and review
   the exact mathematical statement against the literature.
5. Confirm source provenance and human responsibility, and decide separately
   whether to make a public submission.

Palomar's current pipeline checks the Solution with Lean's kernel and then
con-ron, using con-leche when con-ron cannot decide. NanoDa is advisory under
the audited revision. Those are registry procedures, not checks already
performed on this repository. The Challenge and Solution must first compile
before any such comparison can establish a formal result.

The configuration is preparation for review. It is not a Palomar submission,
registration, or assurance of eventual eligibility.
