"""Exact finite exclusion of unavoidable 1-local overlaps below (7, 13, 8).

This checker uses only the Python standard library.  It enumerates all cut
trees and all possible negative-vertex sets in the relevant incidence census,
then checks integer linear-inequality certificates.  It does not check global
nonoverlap, invoke an optimizer, or run Lean.
"""

from collections import Counter
import gzip
import hashlib
import itertools
import json
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parents[2]
CENSUS = ROOT / "data/edge/convex_faced_minima_census.json.gz"
REPORT = ROOT / "data/edge/local_overlap_minima.json.gz"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def selected_maps():
    source = json.loads(gzip.decompress(CENSUS.read_bytes()))
    keys = ("id", "V", "E", "F", "edges", "faces")
    records = [{key: row[key] for key in keys} for row in source["records"]
               if row["V"] <= 6 or row["F"] <= 7]
    require(len(records) == 46, "Expected 46 relevant incidence maps")
    require(len({r["id"] for r in records}) == len(records), "Duplicate map")
    return records


def structural_digest(records):
    data = json.dumps(records, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(data).hexdigest()


def incidence(record):
    n, edges, faces = record["V"], record["edges"], record["faces"]
    require(record["E"] == len(edges) and record["F"] == len(faces),
            "Incorrect counts")
    require(n - len(edges) + len(faces) == 2, "Euler identity failed")
    edge_set = {tuple(e) for e in edges}
    require(len(edge_set) == len(edges), "Duplicate edge")
    require(all(len(e) == 2 and 0 <= e[0] < e[1] < n for e in edges),
            "Invalid edge")
    owners = {edge: [] for edge in edge_set}
    incident_faces = [set() for _ in range(n)]
    for i, face in enumerate(faces):
        require(len(face) >= 3 and len(set(face)) == len(face), "Invalid face")
        require(all(0 <= v < n for v in face), "Invalid face vertex")
        for v in face:
            incident_faces[v].add(i)
        for a, b in zip(face, face[1:] + face[:1]):
            edge = tuple(sorted((a, b)))
            require(edge in owners, "Face edge missing from graph")
            owners[edge].append(i)
    require(all(len(ff) == 2 for ff in owners.values()),
            "Each edge must have two incident faces")
    degrees = [sum(v in e for e in edges) for v in range(n)]
    require(min(degrees) >= 3, "Minimum graph degree must be at least three")
    for v in range(n):
        link = {i: set() for i in incident_faces[v]}
        for edge, (i, j) in owners.items():
            if v in edge:
                link[i].add(j)
                link[j].add(i)
        require(len(link) == degrees[v] and all(len(q) == 2 for q in link.values()),
                "Vertex link is not a cycle")
        seen, todo = set(), [next(iter(link))]
        while todo:
            i = todo.pop()
            if i not in seen:
                seen.add(i)
                todo.extend(link[i] - seen)
        require(seen == set(link), "Disconnected vertex link")
    return owners, incident_faces, degrees


def spanning_trees(record):
    n = record["V"]
    edges = [tuple(e) for e in record["edges"]]
    for selected in itertools.combinations(edges, n - 1):
        parent = list(range(n))

        def find(v):
            while parent[v] != v:
                v = parent[v]
            return v

        for a, b in selected:
            a, b = find(a), find(b)
            if a == b:
                break
            parent[a] = b
        else:
            require(len({find(v) for v in range(n)}) == 1,
                    "Acyclic n-1 edge graph must be connected")
            yield frozenset(selected)


def sectors(owners, incident_faces, cuts, vertex):
    link = {i: set() for i in incident_faces[vertex]}
    for edge, (i, j) in owners.items():
        if vertex in edge and edge not in cuts:
            link[i].add(j)
            link[j].add(i)
    result = []
    remaining = set(link)
    while remaining:
        seen, todo = set(), [min(remaining)]
        while todo:
            i = todo.pop()
            if i not in seen:
                seen.add(i)
                todo.extend(link[i] - seen)
        result.append(tuple(sorted(seen)))
        remaining -= seen
    return result


def tree_data(record):
    owners, incident_faces, degrees = incidence(record)
    candidates = [v for v, degree in enumerate(degrees) if degree > 3]
    data = []
    for cuts in spanning_trees(record):
        cut_degrees = [sum(v in e for e in cuts) for v in range(record["V"])]
        require(min(cut_degrees) >= 1, "Spanning tree misses a vertex")
        blocks = {v: [(v, block) for block in sectors(owners, incident_faces, cuts, v)
                      if len(block) >= 3] for v in candidates}
        strong = frozenset(v for v in candidates if not blocks[v])
        data.append((cuts, cut_degrees, blocks, strong))
    require(bool(data), "Map has no spanning tree")
    return candidates, data


def negative_sets(record, candidates):
    # Geometry gives at least three positive-curvature vertices, and the
    # counting argument in the note gives at most three negative vertices.
    maximum = min(3, record["V"] - 3, len(candidates))
    for size in range(maximum + 1):
        yield from itertools.combinations(candidates, size)


def reduced_clauses(data, negative):
    negative_set = frozenset(negative)
    if any(negative_set <= strong for _, _, _, strong in data):
        return None
    clauses = set()
    for _, cut_degrees, blocks, _ in data:
        if any(cut_degrees[v] < 2 for v in negative):
            continue
        clause = frozenset(block for v in negative for block in blocks[v])
        require(bool(clause), "Unrecognized unconditional local tree")
        clauses.add(clause)
    require(bool(clauses), "No candidate trees for negative set")
    return sorted((c for c in clauses if not any(d < c for d in clauses)),
                  key=lambda c: (len(c), sorted(c)))


def minimal_hitting_sets(clauses):
    """Enumerate every inclusion-minimal transversal, with no SAT oracle."""
    minimal = {frozenset()}
    for clause in clauses:
        enlarged = set()
        for hit in minimal:
            if hit & clause:
                enlarged.add(hit)
            else:
                enlarged.update(hit | {block} for block in clause)
        minimal = set()
        for hit in sorted(enlarged, key=lambda h: (len(h), sorted(h))):
            if not any(old <= hit for old in minimal):
                minimal.add(hit)
    return sorted(minimal, key=lambda h: (len(h), sorted(h)))


def full_negative_blocks(record, negative):
    return {(v, tuple(i for i, f in enumerate(record["faces"]) if v in f))
            for v in negative}


def certificate_support(certificate):
    return {(v, tuple(faces)) for v, faces, _ in certificate["bad_blocks"]}


def verify_certificate(record, certificate, allowed):
    """Verify an integer identity bounding a positive sum of bad sectors."""
    corners = {(v, i) for i, face in enumerate(record["faces"]) for v in face}
    left = {corner: 0 for corner in corners}
    right = {corner: 0 for corner in corners}
    support, weight = set(), 0
    for v, faces, multiplier in certificate["bad_blocks"]:
        block = (v, tuple(faces))
        require(block in allowed and block not in support, "Invalid bad block")
        require(type(multiplier) is int and multiplier > 0, "Invalid block weight")
        support.add(block)
        weight += multiplier
        for i in faces:
            require((v, i) in corners, "Invalid sector corner")
            left[v, i] += multiplier
    require(weight > 0, "Certificate has no strict inequality")
    bound, seen = 0, set()
    for i, multiplier in certificate["face_multipliers"]:
        require(type(i) is int and 0 <= i < len(record["faces"])
                and i not in seen and type(multiplier) is int,
                "Invalid face multiplier")
        seen.add(i)
        bound += multiplier * (len(record["faces"][i]) - 2)
        for v in record["faces"][i]:
            right[v, i] += multiplier
    for field, sign in (("upper_multipliers", 1), ("lower_multipliers", -1)):
        seen = set()
        for v, i, multiplier in certificate[field]:
            require((v, i) in corners and (v, i) not in seen
                    and type(multiplier) is int and multiplier > 0,
                    "Invalid corner multiplier")
            seen.add((v, i))
            right[v, i] += sign * multiplier
            if sign == 1:
                bound += multiplier
    require(left == right, "Integer coefficient identity failed")
    require(bound <= 2 * weight, "Certificate does not contradict strict sectors")
    require(certificate["upper_bound"] == bound
            and certificate["strict_lower_bound"] == 2 * weight,
            "Incorrect certificate bounds")
    return support


def check(report):
    records = selected_maps()
    require(report["schema_version"] == 1, "Unknown report version")
    require(report["cell_maps"] == records, "Report incidence maps differ from census")
    require(report["structural_sha256"] == structural_digest(records),
            "Structural digest mismatch")
    rows = {}
    for row in report["exceptional_cases"]:
        key = (row["id"], tuple(row["negative_vertices"]))
        require(key not in rows, "Duplicate exceptional case")
        rows[key] = row
    counts = Counter(cell_maps=len(records))
    needed = set()
    for record in records:
        candidates, data = tree_data(record)
        counts["primal_spanning_trees"] += len(data)
        for negative in negative_sets(record, candidates):
            counts["negative_sets"] += 1
            clauses = reduced_clauses(data, negative)
            if clauses is None:
                counts["sets_with_two_face_sector_tree"] += 1
                continue
            key = (record["id"], negative)
            needed.add(key)
            require(key in rows, f"Missing certificate case {key}")
            row = rows[key]
            full = full_negative_blocks(record, negative)
            allowed = set().union(*clauses) | full
            supports = [verify_certificate(record, certificate, allowed)
                        for certificate in row["certificates"]]
            counts["integer_certificates"] += len(supports)
            hits = minimal_hitting_sets(clauses)
            require(len(clauses) == row["reduced_tree_clauses"]
                    and len(hits) == row["minimal_hitting_sets"],
                    "Incorrect exhaustive-case counts")
            counts["minimal_hitting_sets"] += len(hits)
            for hit in hits:
                require(any(support <= hit | full for support in supports),
                        f"Unexcluded possible angle pattern in {key}")
    require(set(rows) == needed, "Extraneous exceptional cases")
    counts["exceptional_negative_sets"] = len(needed)
    require(dict(counts) == report["counts"], "Report count mismatch")
    return {**counts, "structural_sha256": structural_digest(records),
            "arithmetic": "integers only; no optimizer or Lean invocation",
            "scope": "all vertex sectors can be at most 2*pi; global overlap is not excluded"}


def main():
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else REPORT
    raw = path.read_bytes()
    report = json.loads(gzip.decompress(raw) if path.suffix == ".gz" else raw)
    result = check(report)
    result["report_sha256"] = hashlib.sha256(raw).hexdigest()
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
