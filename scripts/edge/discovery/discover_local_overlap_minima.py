"""Discover integer certificates for the local-overlap minimum checker.

SciPy is used only here to discover dual multipliers.  The production checker
reconstructs the complete discrete case split and verifies all resulting
identities with integers alone.
"""

from collections import Counter
from fractions import Fraction
from functools import reduce
import gzip
import json
from math import gcd, lcm
from pathlib import Path
import sys

import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import local_overlap_minima as replay


def discover_certificate(record, negative, hitting_set):
    blocks = sorted(hitting_set | replay.full_negative_blocks(record, negative))
    corners = [(v, i) for i, f in enumerate(record["faces"]) for v in f]
    indices = {corner: i for i, corner in enumerate(corners)}
    n = len(corners)
    inequalities = []
    for vertex, faces in blocks:
        row = np.zeros(n + 1)
        for i in faces:
            row[indices[vertex, i]] = -1
        row[-1] = 1
        inequalities.append(row)
    equalities, values = [], []
    for i, face in enumerate(record["faces"]):
        row = np.zeros(n + 1)
        for v in face:
            row[indices[v, i]] = 1
        equalities.append(row)
        values.append(len(face) - 2)
    objective = np.zeros(n + 1)
    objective[-1] = -1
    result = linprog(objective, A_ub=inequalities, b_ub=[-2] * len(blocks),
                     A_eq=equalities, b_eq=values,
                     bounds=[(0, 1)] * n + [(None, None)], method="highs")
    replay.require(result.success and result.x[-1] < 1e-7,
                   f"No discovered dual for {record['id']} {negative}")
    approximate = np.r_[-result.ineqlin.marginals, -result.eqlin.marginals,
                        -result.upper.marginals[:-1], result.lower.marginals[:-1]]
    rational = [Fraction(float(value)).limit_denominator(10000)
                for value in approximate]
    denominator = lcm(*(value.denominator for value in rational))
    integers = [int(value * denominator) for value in rational]
    divisor = reduce(gcd, integers)
    integers = [value // divisor for value in integers]
    m, nf = len(blocks), len(record["faces"])
    weights = integers[:m]
    equal = integers[m:m + nf]
    upper = integers[m + nf:m + nf + n]
    lower = integers[m + nf + n:]
    certificate = {
        "bad_blocks": [[v, list(faces), weights[k]]
                       for k, (v, faces) in enumerate(blocks) if weights[k]],
        "face_multipliers": [[i, x] for i, x in enumerate(equal) if x],
        "upper_multipliers": [[v, i, upper[j]]
                              for j, (v, i) in enumerate(corners) if upper[j]],
        "lower_multipliers": [[v, i, lower[j]]
                              for j, (v, i) in enumerate(corners) if lower[j]],
        "upper_bound": sum(x * (len(f) - 2)
                           for x, f in zip(equal, record["faces"])) + sum(upper),
        "strict_lower_bound": 2 * sum(weights),
    }
    replay.verify_certificate(record, certificate, set(blocks))
    return certificate


def main():
    records = replay.selected_maps()
    counts = Counter(cell_maps=len(records))
    rows = []
    for record in records:
        candidates, data = replay.tree_data(record)
        counts["primal_spanning_trees"] += len(data)
        for negative in replay.negative_sets(record, candidates):
            counts["negative_sets"] += 1
            clauses = replay.reduced_clauses(data, negative)
            if clauses is None:
                counts["sets_with_two_face_sector_tree"] += 1
                continue
            hits = replay.minimal_hitting_sets(clauses)
            full = replay.full_negative_blocks(record, negative)
            certificates, supports = [], []
            for hit in hits:
                if any(support <= hit | full for support in supports):
                    continue
                certificate = discover_certificate(record, negative, hit)
                certificates.append(certificate)
                supports.append(replay.certificate_support(certificate))
            rows.append({"id": record["id"], "negative_vertices": list(negative),
                         "reduced_tree_clauses": len(clauses),
                         "minimal_hitting_sets": len(hits),
                         "certificates": certificates})
            counts["integer_certificates"] += len(certificates)
            counts["minimal_hitting_sets"] += len(hits)
    counts["exceptional_negative_sets"] = len(rows)
    report = {
        "schema_version": 1,
        "scope": "All vertex sectors can be at most 2*pi when V<=6 or F<=7; "
                 "this does not imply global nonoverlap.",
        "discovery": "SciPy HiGHS dual discovery; every exported coefficient "
                     "identity is independently replayed with integers.",
        "structural_sha256": replay.structural_digest(records),
        "cell_maps": records,
        "counts": dict(counts),
        "exceptional_cases": rows,
    }
    result = replay.check(report)
    payload = json.dumps(report, sort_keys=True, separators=(",", ":")).encode() + b"\n"
    replay.REPORT.write_bytes(gzip.compress(payload, mtime=0))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
