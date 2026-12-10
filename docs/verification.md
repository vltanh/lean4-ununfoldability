# Verification

## Current uncompiled checkpoint

The latest PR #3 continuation was reviewed at source level only. No Lean or
Lake process, build, elaboration, axiom audit, or CI was run. The commands
below are for a later verification pass. The full minimum theorem is now
assembled in `Ununfoldability/Vertex/Minimum.lean`. The new modules and separate
vertex proof entry point have been added to the relevant audit imports, but
those audits have not been executed for this checkpoint.

Source-only checks cover whitespace, local import existence and cycles,
audit-module coverage, and the absence of admitted proofs, custom axioms, or
external proof oracles in the new modules. These checks do not establish
successful Lean elaboration or kernel verification.

## Lean and Comparator

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=Palomar/comparator.json
```

The axiom audit covers the edge and vertex libraries and Palomar Solution, including private declarations, and requires only `propext`, `Classical.choice`, and `Quot.sound`. The Challenge imports Mathlib and declares the statements to be compared. Its deliberate `sorry` proofs are outside the Solution and axiom audit.

The family certificate is ordinary Lean data. Kernel reduction checks each parameter cell, and the real soundness proofs transfer the resulting inclusions and inequalities to strict interior overlap. The intervals cover $[0,1]$ and the physical family is $0<r\le1$.

## Arithmetic replays

Run the rational edge-certificate replay from the repository root.

```sh
python3 scripts/edge/audit_lean_certificate.py --replay
python3 scripts/edge/export_lean_certificate.py --check
```

The replay checks the embedded Lean initializers against the independent rational data, matches the tree table and the hinge order, and verifies the closed interval cover, radical enclosures, and strict signs. The exporter check confirms that the rational data generate the committed Lean sources.

## Vertex proofs

The six-face lower bound prints the support models, symmetry representatives, allowed hinge paths, and decision tables. The seven-face obstruction tests the integer realization and proves the obstruction for the full rotation range and both orientations. The chain proof checks the retained-face incidences, survives merging of coplanar faces, and constructs a layout attaining the lower bound on components. The manuscripts give the geometric arguments. [Proofs](proof/README.md)

The optional checks reproduce the integer-coordinate tests and the finite support-path tables.

```sh
python3 scripts/vertex/vertex_geometry_check.py
python3 scripts/vertex/vertex_smaller_integer_check.py
python3 scripts/vertex/vertex_lower_hand_tables_check.py
python3 scripts/vertex/vertex_double_truncation_check.py
```

[Statement correspondence](definitions.md) · [Research and verification record](CREDITS.md)


## Vertex and edge count minima

The [count-minima proof](proof/vertex/count-minima.md) establishes that every topologically convex embedded polyhedral sphere with at most nine vertices vertex-unfolds. The existing ten-vertex, fifteen-edge, seven-face example attains the resulting sharp bounds.

```sh
python3 scripts/vertex/minima/verify_minima.py
```

This replay uses only the Python standard library, with third-party site packages disabled. It verifies the exhaustive incidence certificate, 1,604,625 support-model assignments, every weak-hull refinement and geometric completion alternative, and the smaller printed hand tables. The final count is zero unresolved cases. Coplanarity, notch, and affine-height arguments are proved in the companion notes and independently audited; they are mathematical premises of this Python replay.

The vertex Lean components have a separate build and axiom audit:

```sh
lake build Ununfoldability.Vertex
lake env lean scripts/AuditVertex.lean
python3 scripts/vertex/minima/export_lean_certificate.py --check
python3 scripts/vertex/minima/export_lean_incidence.py --check
python3 -S scripts/vertex/minima/noncrossing_trails.py
```

The source exporters are optional maintenance tools. Lean reads only committed
Lean data and verifies its own certificate predicates. The draft now composes
the actual polygon geometry, complete incidence census, every residual case,
general whole-face unfoldings, and the sharp spherical example into the full
minimum theorem. These source proofs have not been elaborated or kernel
checked. [Statement boundaries and source map](proof/vertex/lean-formalization.md).

To bound peak memory, the optional sequential build driver checks the same
Lean files and resumes only from matching source, dependency, toolchain, and
artifact hashes:

```sh
lake env python3 scripts/vertex/minima/check_lean.py
```

`scripts/AuditVertexGeometry.lean` separately audits the geometry and generic
checkers without importing the generated finite data. The full vertex audit
also covers every generated certificate proof and its private declarations.
