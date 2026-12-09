# Verification record

Prepared 9 December 2026. **No Lean, Lake, CI, Comparator, or independent-kernel
execution was performed.** The user explicitly requested an uncompiled draft.

## Vertex strengthening: hand-proof checks

The vertex work is pen-and-paper only. Its definitions quantify over all
rigid planar placements of intact original faces, including arbitrary hinge
rotations and both orientation choices. No vertex theorem is claimed as a
Lean declaration.

The ten-vertex, seven-face coordinates were checked with exact integer and
rational arithmetic. The seven supporting planes, edge incidences, degree
three at every vertex, and the strict hinge inequalities pass
`python research/vertex_smaller_integer_check.py`. Separate geometric
reviews checked the union-of-tetrahedra boundary description, embeddedness,
star-shapedness, all pairwise face intersections, and the interior edge
crossing for every locally permissible rotation. The continuous parameter
family is proved by displayed strict algebraic inequalities.

For the six-face lower bound, the complete dual-graph classification and
all geometric cases are printed in `paper/vertex_minimum_faces.pdf`.
The two seven-vertex cases and the cube were independently reviewed.
The cube audit regenerated all 3,000 permitted exceptional-corner assignments,
the 48 combinatorial symmetries, all 79 orbit representatives, and the
Burnside counts. Every printed path has the correct incidences, distinct
hinges, and admissible supporting pairs. The standard-library replay
`python research/vertex_lower_hand_tables_check.py` also checks the printed
small-case paths directly.

The final twice-truncated-tetrahedron case received an independent geometric
and table audit. All fifteen pentagon support models, fourteen named model
sets, nine quadrilateral symmetry orbits, thirty-two paths, and 135 decision
cells were reconstructed from the printed document and passed. The sole
uncovered model assignment has actual triangular hulls and leaves only two
possible global convex-hull vertices, so it is impossible. The reproducible
standard-library check is `python research/vertex_double_truncation_check.py`.
Two separate reviews also verified the exhaustive seven-type classification.
Together these arguments establish the draft's sharp face conclusion
\(F_{\min}=7\), while leaving the separate vertex and edge minima open.

The all-\(k\) component theorem in `docs/VERTEX_COMPONENTS.md` received a
separate mathematical audit. This covered the chain's embedded sphere
topology, merging of coplanar faces, the exact counts, survival of every
original mixed-hinge obstruction, and the explicit layouts attaining
exactly \(k+1\) components. The proof does not infer star-shapedness for
the assembled chain.

The computational checks audit the displayed arguments; they are not
premises of the hand proof. Coordinated-agent review is not independent
human peer review. The earlier edge Lean sources and Palomar declarations
remain separate from this vertex work.

## Earlier edge result: mathematical checks performed

The hand proof was independently reviewed by coordinated agents, including its
forced-cut reduction, strict angular comparisons, rational overlap witness,
uniform longitudinal-family inequalities, and tetrahedron lower-bound argument.
This was not independent human peer review.

Two independent exact-rational checks of the original `n=1` example passed all
45 dual spanning trees: one uses separating axes, and one uses a rational point
strictly inside two triangles from different original faces. They use Python's
integer arithmetic and `fractions.Fraction`, with radical enclosures verified
by squaring rational endpoints.

The family certificate uses 24-bit dyadic outward rounding and 578 closed
rational intervals. Its serialized compact form was replayed exactly:

```text
EXACT_REPLAY_PASSED 578 cells 26010 tree/cell cases
```

The cover is the entire closed normalized interval `[0,1]`. Physical geometric
claims use `0<r≤1`; `r=0` is only a limiting coordinate calculation. In each
case, all six strict orientation inequalities were positive. This certifies
interior overlap, not a boundary contact.

The vertex-unfolding drawing was produced from explicit length-preserving
formulas and visually inspected. The proof of nonoverlap is separation into
successive vertical strips, rather than the drawing or its floating-point
coordinates.

## Static source checks

The tree table contains precisely the generator's 45 valid parent functions;
all 12 legal oriented hinges agree with the original oriented face boundaries.
The Lean interval interpreter matches the exact replay's arithmetic operations
and final-coordinate outward rounding. The embedded data are ordinary Lean
source; the Solution never reads the JSON file or invokes the generators.

The Solution dependency closure is intended to be admission-free and to use
only standard permitted axioms. Static source scans, complete internal import
resolution, Challenge size and independence, fixed dependency revisions,
JSON/TOML/YAML syntax, and metadata-schema checks are recorded during PR
preparation. Static scans cannot establish elaboration, theorem validity, or
an actual axiom dependency report.

An independent parser also read every embedded Lean initializer, compared it
with the JSON, and replayed the inequalities using a separate rational
implementation. It verified all 6,936 legal hinge/cell coefficient checks and
all 156,060 strict orientation inequalities. The smallest lower bound was
`70832701719131 / 879609302220800 > 0`. The optional audit is reproducible with
`python research/audit_lean_certificate.py --replay`.

## Outstanding checks

Lean may still report syntax, elaboration, API, proof, or resource-limit errors.
The 578 individual finite-check proofs have not been timed. A later compilation
and Comparator run must establish that the scripts elaborate and replay within
the chosen resource limits. No generated certificate proof is accepted on the
authority of Python, a numerical computation, or an unchecked axiom.

The precise selected claims and the mathematical interpretation of the model
are in [STATEMENT_FIDELITY.md](STATEMENT_FIDELITY.md). The generic extraction of a
rooted rigid tree net from an abstract polyhedral surface, embeddedness, global
minimality, perturbation stability, and vertex unfolding are not separately
formalized by the selected Lean declarations.
