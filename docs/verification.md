# Verification

## Lean and Comparator

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=Palomar/comparator.json
```

The axiom audit covers the edge library and Palomar Solution, including private declarations, and requires only `propext`, `Classical.choice`, and `Quot.sound`. The Challenge imports Mathlib and declares the statements to be compared. Its deliberate `sorry` proofs are outside the Solution and axiom audit.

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

This replay uses only the Python standard library, with third-party site packages disabled. It verifies the exhaustive incidence certificate, 1,604,625 support-model assignments, every weak-hull refinement and geometric completion alternative, and the smaller printed hand tables. The final count is zero unresolved cases. Coplanarity, notch, and affine-height arguments are proved in the companion notes and independently audited; they are mathematical premises of the finite replay. No Lean formalization or compilation is claimed for these new lower bounds.
