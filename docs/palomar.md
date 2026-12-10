# Palomar package

| Item | Path or value |
| --- | --- |
| Statements | [Palomar/Challenge.lean](../Palomar/Challenge.lean) |
| Proof entry point | [Palomar/Solution.lean](../Palomar/Solution.lean) |
| Comparator configuration | [Palomar/comparator.json](../Palomar/comparator.json) |
| Submission metadata | [Palomar/formalization.yaml](../Palomar/formalization.yaml) |
| Lean | `v4.36.0` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, release `v4.36.0` |

The submissions selected in the Comparator configuration are
`UnunfoldabilityChallenge.edgeCounterexample` and
`UnunfoldabilityChallenge.family_edgeCounterexample`. Both use the explicit
rigid edge-tree model for the concave quadrangular pyramid. The Challenge's
definitions match the library, and the Solution obtains its proofs from the
edge library. [Verification commands](verification.md) · [Scope](definitions.md)

The dispatchable [preflight workflow](../.github/workflows/palomar_preflight.yml)
supplies both package paths to the pinned verifier. Palomar submission uses a
public GitHub repository and an immutable commit. [Registry policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)

The new vertex library is not a second Palomar submission. It formalizes
finite support reductions and geometric ingredients, while the unconditional
minimum theorem and its embedded-surface foundations remain unfinished.
[Vertex formalization status](proof/vertex/lean-formalization.md).
