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
python3 research/audit_lean_certificate.py --replay
```

It checks the embedded Lean initializers against the independent rational data, matches the tree table and the hinge order, and checks the closed interval cover, radical enclosures, and strict signs. The Python replay is independent of the Lean proof.

## Vertex proofs

The six-face lower bound prints the support models, symmetry representatives, allowed hinge paths, and decision tables. The seven-face obstruction tests the integer realization and proves the obstruction for the full rotation range and both orientations. The chain proof checks the retained-face incidences, survives merging of coplanar faces, and constructs a layout attaining the lower bound on components. The manuscripts give the geometric arguments. [Proofs](paper/README.md#proofs)

The optional checks reproduce the integer-coordinate tests and the finite support-path tables.

```sh
python3 research/vertex_smaller_integer_check.py
python3 research/vertex_lower_hand_tables_check.py
python3 research/vertex_double_truncation_check.py
```

[Statement correspondence](STATEMENT_FIDELITY.md) · [Research and verification record](CREDITS.md)
