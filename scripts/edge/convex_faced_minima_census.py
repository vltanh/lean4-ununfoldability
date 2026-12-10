#!/usr/bin/env python3
"""Export/check the historical 314 types and the current 46-type minimum search.

Uses only the Python standard library and the repository's finite sphere/link
checkers.  All 301 maps with at most eight vertices are dualized; the 44 maps
with at most seven vertices are also retained directly.  Deduplication uses
actual vertex bijections preserving edges AND every face boundary cycle.
Every source-to-representative vertex/face permutation is saved and checked.

The source census's coverage theorem and polyhedral duality are mathematical
premises; this script checks the finite export, not those general theorems.
Geometric closure labels refer to the separate mathematical proofs for convex
pyramids, domes with at most one nontrivalent vertex, and triangular bipyramids.
The integer seven-vertex obstruction changes the active target to V <= 6 or
F <= 7, containing 46 types, of which 15 have universal unfolding proofs.
The historical envelope retains its identifiers; CF022 and CF084 have explicit
obstruction witnesses, not universal unfolding closures. Separate exact
checkers verify their coordinates. No Lean proofs are checked.

  python3 scripts/edge/convex_faced_minima_census.py --write
  python3 scripts/edge/convex_faced_minima_census.py --check
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import gzip
import hashlib
import io
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts/vertex/minima"))
from minima_graph_verify_certificate import (  # noqa: E402
    adjacency, cyclic_key, edge, require, three_connected, verify_sphere,
)
from noncrossing_trails import check_rotations, vertex_rotations  # noqa: E402

SOURCE = ROOT / "data/vertex/minima/minima_cell_census.json.gz"
OUTPUT = ROOT / "data/edge/convex_faced_minima_census.json.gz"
SOURCE_SHA256 = "60d8b0b770c8f3c8e453dd95832f0ba5daf17fa70bd1a00775bb646f6627b43a"
EXPECTED_FAMILIES = {
    (4, 6, 4): 1, (5, 8, 5): 1, (5, 9, 6): 1,
    (6, 9, 5): 1, (6, 10, 6): 2, (6, 11, 7): 2, (6, 12, 8): 2,
    (7, 11, 6): 2, (7, 12, 7): 8, (7, 13, 8): 11,
    (7, 14, 9): 8, (7, 15, 10): 5,
    (8, 12, 6): 2, (8, 13, 7): 11, (8, 14, 8): 42,
    (9, 14, 7): 8, (9, 15, 8): 74,
    (10, 15, 7): 5, (10, 16, 8): 76,
    (11, 17, 8): 38, (12, 18, 8): 14,
}


def cellular_map(n, edges, faces, label):
    """Normalize individual cycles, preserving their face indices."""
    edges = sorted(edge(*uv) for uv in edges)
    faces = [list(cyclic_key(face)) for face in faces]
    require(len(edges) == len(set(edges)), f"{label}: repeated edge")
    require(all(0 <= u < v < n for u, v in edges), f"{label}: invalid edge")
    require(three_connected(n, set(edges)), f"{label}: not three-connected")
    verify_sphere(n, set(edges), faces, label)
    rotations = vertex_rotations(n, faces)
    require(check_rotations(n, faces, rotations), f"{label}: invalid rotations")
    return {"V": n, "E": len(edges), "F": len(faces),
            "edges": [list(uv) for uv in edges], "faces": faces,
            "vertex_rotations": rotations}


def edge_owners(m):
    owners = defaultdict(list)
    for f, cycle in enumerate(m["faces"]):
        for i, u in enumerate(cycle):
            owners[edge(u, cycle[(i + 1) % len(cycle)])].append(f)
    require(all(len(fs) == 2 for fs in owners.values()), "Invalid edge owners")
    return owners


def dual(m, label):
    """Dual vertices are primal faces; dual faces are primal vertex links."""
    result = cellular_map(m["F"], list(edge_owners(m).values()),
                          m["vertex_rotations"], label)
    require(result["E"] == m["E"] and result["F"] == m["V"],
            f"{label}: dual counts")
    # Thus the saved dual rotations also reconstruct the original face cycles.
    require(result["vertex_rotations"] == m["faces"],
            f"{label}: dual vertex rotations do not recover primal boundaries")
    return result


def invariants(m):
    neighbors = adjacency(m["V"], m["edges"])
    return (m["V"], m["E"], m["F"],
            tuple(sorted(map(len, neighbors))),
            tuple(sorted(map(len, m["faces"]))))


def colors(m):
    """Isomorphism-invariant refinement, used only to prune bijection search."""
    neighbors = adjacency(m["V"], m["edges"])
    signatures = [(len(neighbors[v]), tuple(sorted(
        len(face) for face in m["faces"] if v in face)))
        for v in range(m["V"])]
    labels = {s: i for i, s in enumerate(sorted(set(signatures)))}
    current = [labels[s] for s in signatures]
    while True:
        signatures = [(current[v], tuple(sorted(current[w] for w in neighbors[v])))
                      for v in range(m["V"])]
        labels = {s: i for i, s in enumerate(sorted(set(signatures)))}
        refined = [labels[s] for s in signatures]
        if len(set(refined)) == len(set(current)):
            return neighbors, refined
        current = refined


def face_permutation(a, b, permutation):
    target = {cyclic_key(face): i for i, face in enumerate(b["faces"])}
    image = [cyclic_key([permutation[v] for v in face]) for face in a["faces"]]
    if len(target) != b["F"] or set(image) != set(target):
        return None
    return [target[face] for face in image]


def isomorphism(a, b):
    """Return a face-preserving actual bijection, never a hash-based match."""
    if invariants(a) != invariants(b):
        return None
    aa, ac = colors(a)
    ba, bc = colors(b)
    if sorted(ac) != sorted(bc):
        return None
    n = a["V"]
    permutation = [-1] * n
    used = set()
    target_faces = {cyclic_key(face) for face in b["faces"]}

    def visit():
        if len(used) == n:
            q = face_permutation(a, b, permutation)
            return (permutation.copy(), q) if q is not None else None
        choices = []
        for v in range(n):
            if permutation[v] >= 0:
                continue
            viable = [w for w in range(n) if w not in used and ac[v] == bc[w]
                      and all((u in aa[v]) == (permutation[u] in ba[w])
                              for u in range(n) if permutation[u] >= 0)]
            if not viable:
                return None
            choices.append((len(viable), -sum(permutation[u] >= 0 for u in aa[v]),
                            v, viable))
        _, _, v, viable = min(choices)
        for w in viable:
            permutation[v] = w
            used.add(w)
            # A completed face must already match an entire target boundary.
            compatible = all(
                any(permutation[u] < 0 for u in face)
                or cyclic_key([permutation[u] for u in face]) in target_faces
                for face in a["faces"] if v in face)
            found = visit() if compatible else None
            if found is not None:
                return found
            used.remove(w)
            permutation[v] = -1
        return None

    return visit()


def check_witness(a, b, p, q, label):
    require(sorted(p) == list(range(a["V"])), f"{label}: vertex permutation")
    require(sorted(q) == list(range(a["F"])), f"{label}: face permutation")
    require((a["V"], a["E"], a["F"]) == (b["V"], b["E"], b["F"]),
            f"{label}: changed counts")
    require({edge(p[u], p[v]) for u, v in a["edges"]}
            == {tuple(uv) for uv in b["edges"]}, f"{label}: edge image")
    for f, face in enumerate(a["faces"]):
        require(cyclic_key([p[v] for v in face]) == cyclic_key(b["faces"][q[f]]),
                f"{label}: face boundary image")
    for v, rotation in enumerate(a["vertex_rotations"]):
        require(cyclic_key([q[f] for f in rotation])
                == cyclic_key(b["vertex_rotations"][p[v]]),
                f"{label}: vertex rotation image")


def geometric_closure_witnesses(m):
    """Recognize exact incidences for the proved geometric families."""
    witnesses = []
    faces = m["faces"]
    codes = {cyclic_key(face) for face in faces}
    for f, base in enumerate(faces):
        if len(base) != m["V"] - 1:
            continue
        apex, = set(range(m["V"])) - set(base)
        pyramid = {cyclic_key(base)} | {
            cyclic_key([apex, u, base[(i + 1) % len(base)]])
            for i, u in enumerate(base)}
        if codes == pyramid:
            witnesses.append({"class": "convex_base_pyramid", "base_face": f,
                              "apex_vertex": apex})
            break
    neighbors = adjacency(m["V"], m["edges"])
    exceptional = [v for v, ns in enumerate(neighbors) if len(ns) != 3]
    if len(exceptional) <= 1:
        adjacent = [set() for _ in faces]
        for f, g in edge_owners(m).values():
            adjacent[f].add(g)
            adjacent[g].add(f)
        for f, ns in enumerate(adjacent):
            if ns == set(range(m["F"])) - {f}:
                if exceptional:
                    witnesses.append({"class": "one_exception_dome",
                                      "base_face": f,
                                      "exceptional_vertex": exceptional[0]})
                else:
                    witnesses.append({"class": "cubic_dome", "base_face": f})
                break
    if (m["V"], m["E"], m["F"]) == (5, 9, 6):
        neighbors = adjacency(m["V"], m["edges"])
        apices = [v for v, ns in enumerate(neighbors) if len(ns) == 3]
        equator = [v for v, ns in enumerate(neighbors) if len(ns) == 4]
        if len(apices) == 2 and len(equator) == 3:
            expected = {cyclic_key([apex, u, equator[(i + 1) % 3]])
                        for apex in apices for i, u in enumerate(equator)}
            if codes == expected:
                witnesses.append({"class": "triangular_bipyramid",
                                  "apex_vertices": apices,
                                  "equator_vertices": equator})
    return witnesses


def build():
    raw = SOURCE.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == SOURCE_SHA256, "Source census hash")
    source = json.loads(gzip.decompress(raw))
    require(source["format"] == "cell-deletion-census-v1", "Source census format")
    selected = sorted((r for r in source["records"] if r["V"] <= 8),
                      key=lambda r: (r["V"], len(r["edges"]), r["id"]))
    require(Counter(r["V"] for r in selected) == {4: 1, 5: 2, 6: 7, 7: 34, 8: 257},
            "Source counts for orders four through eight")
    require(len({r["id"] for r in selected}) == 301, "Source identifiers")
    primal = {r["id"]: cellular_map(r["V"], r["edges"], r["faces"], r["id"])
              for r in selected}
    candidates = [("dual", r["id"], dual(primal[r["id"]], "dual:" + r["id"]))
                  for r in selected]
    candidates += [("original", r["id"], primal[r["id"]])
                   for r in selected if r["V"] <= 7]
    representatives, buckets, witnesses = [], defaultdict(list), []
    for operation, source_id, candidate in candidates:
        key = invariants(candidate)
        found = None
        for index in buckets[key]:
            match = isomorphism(candidate, representatives[index])
            if match is not None:
                found = (index, *match)
                break
        if found is None:
            index = len(representatives)
            candidate = dict(candidate, origin={"operation": operation,
                                               "source_record": source_id})
            representatives.append(candidate)
            buckets[key].append(index)
            found = (index, list(range(candidate["V"])), list(range(candidate["F"])))
        index, p, q = found
        check_witness(candidate, representatives[index], p, q, operation + ":" + source_id)
        witnesses.append({"operation": operation, "source_record": source_id,
                          "representative": index, "vertex_permutation": p,
                          "face_permutation": q})

    order = sorted(range(len(representatives)), key=lambda i: (
        representatives[i]["V"], representatives[i]["E"], representatives[i]["F"],
        representatives[i]["edges"], representatives[i]["faces"]))
    identifiers = {old: f"CF{new:03d}" for new, old in enumerate(order)}
    records = []
    for old in order:
        record = dict(representatives[old], id=identifiers[old])
        record["closure_witnesses"] = geometric_closure_witnesses(record)
        record["geometric_status"] = (
            "all_realizations_edge_unfoldable_mathematical_proof_not_Lean"
            if record["closure_witnesses"] else "open")
        record["in_current_minimum_search"] = record["V"] <= 6 or record["F"] <= 7
        record["obstruction_witnesses"] = []
        if record["id"] == "CF022":
            from convex_faced_seven_vertex_certificate import FACES, VERTICES
            obstruction_edges = sorted({edge(u, v) for face in FACES
                                        for u, v in zip(face, face[1:] + face[:1])})
            require(record["V"] == len(VERTICES)
                    and record["edges"] == [list(e) for e in obstruction_edges]
                    and {cyclic_key(f) for f in record["faces"]}
                        == {cyclic_key(f) for f in FACES},
                    "The seven-vertex obstruction has changed cellular type")
            require(not record["closure_witnesses"], "Obstruction contradicts closure label")
            record["obstruction_witnesses"] = [{
                "class": "integer_seven_vertex_star_shaped_obstruction",
                "proof_note": "docs/proof/edge/convex-faced-seven-vertices.md",
                "certificate": "data/edge/convex_faced_seven_vertex_certificate.json",
                "checker": "scripts/edge/convex_faced_seven_vertex_certificate.py"}]
            record["geometric_status"] = (
                "contains_edge_ununfoldable_realization_mathematical_proof_not_Lean")
        if record["id"] == "CF084":
            from convex_faced_eight_certificate import FACES, VERTICES, edges_and_owners
            obstruction_edges, _ = edges_and_owners(FACES)
            require(record["V"] == len(VERTICES)
                    and record["edges"] == [list(e) for e in obstruction_edges]
                    and {cyclic_key(f) for f in record["faces"]}
                        == {cyclic_key(f) for f in FACES},
                    "The eight-face obstruction has changed cellular type")
            require(not record["closure_witnesses"], "Obstruction contradicts closure label")
            record["obstruction_witnesses"] = [{
                "class": "integer_eight_face_star_shaped_obstruction",
                "proof_note": "docs/proof/edge/convex-faced-eight.md",
                "certificate": "data/edge/convex_faced_eight_certificate.json",
                "checker": "scripts/edge/convex_faced_eight_certificate.py"}]
            record["geometric_status"] = (
                "contains_edge_ununfoldable_realization_mathematical_proof_not_Lean")
        records.append(record)
    for witness in witnesses:
        witness["representative"] = identifiers[witness["representative"]]
    family_counts = Counter((r["V"], r["E"], r["F"]) for r in records)
    require(family_counts == EXPECTED_FAMILIES, "Derived family count table")
    dual_ids = {w["representative"] for w in witnesses if w["operation"] == "dual"}
    original_ids = {w["representative"] for w in witnesses if w["operation"] == "original"}
    require((len(records), len(dual_ids), len(original_ids), len(dual_ids & original_ids))
            == (314, 301, 44, 31), "Distinct type counts and branch intersection")
    require(all(r["closure_witnesses"] for r in records if r["F"] <= 5),
            "An at-most-five-face case lacks its proof witness")
    require(all(r["closure_witnesses"] for r in records if r["V"] <= 5),
            "An at-most-five-vertex case lacks its proof witness")
    closed = [r for r in records if r["closure_witnesses"]]
    obstructed = [r for r in records if r["obstruction_witnesses"]]
    require([r["id"] for r in obstructed] == ["CF022", "CF084"], "Obstruction types")
    active = [r for r in records if r["in_current_minimum_search"]]
    active_closed = [r for r in active if r["closure_witnesses"]]
    active_v = {r["id"] for r in active if r["V"] <= 6}
    active_f = {r["id"] for r in active if r["F"] <= 7}
    require((len(active_v), len(active_f), len(active_v & active_f),
             len(active), len(active_closed)) == (10, 44, 8, 46, 15),
            "Current minimum search counts")
    require(not any(r["obstruction_witnesses"] for r in active),
            "A smaller obstruction changes the minimum target")
    closed_counts = Counter((r["V"], r["E"], r["F"]) for r in closed)
    obstructed_counts = Counter((r["V"], r["E"], r["F"]) for r in obstructed)
    classes = Counter(w["class"] for r in closed for w in r["closure_witnesses"])
    return {
        "format": "convex-faced-minima-cellular-census-v1",
        "scope": "Simple three-connected spherical cell maps with V <= 7 or F <= 8.",
        "current_minimum_search": {
            "scope": "V <= 6 or F <= 7; sharpness target for the (7,13,8) obstruction",
            "upper_bound_example": {"V": 7, "E": 13, "F": 8, "type": "CF022"},
            "vertex_branch_types": 10, "face_branch_types": 44,
            "branch_intersection": 8, "distinct_types": len(active),
            "closed_types": len(active_closed),
            "open_types": len(active) - len(active_closed),
            "type_ids": [r["id"] for r in active],
            "open_type_ids": [r["id"] for r in active if not r["closure_witnesses"]],
            "status": "Sharp minima remain open; each open type has continuous geometry."},
        "source": {"path": str(SOURCE.relative_to(ROOT)), "sha256": SOURCE_SHA256,
                   "format": source["format"],
                   "selected_counts_by_vertices": {str(n): k for n, k in
                       sorted(Counter(r["V"] for r in selected).items())}},
        "coverage_premises": [
            "Completeness of the existing cell-deletion census through eight vertices.",
            "Polyhedral duality for simple three-connected spherical cell maps."],
        "geometry": {
            "proof_note": "docs/proof/edge/convex-faced-minima.md",
            "closed_classes": {
                "convex_base_pyramid": "Convex base and an apex outside its plane give a convex pyramid; apply the dome theorem.",
                "cubic_dome": "Cubic convex-faced embedded spheres are convex, including coplanar subdivisions; apply the dome theorem to the indicated base.",
                "one_exception_dome": "With one nontrivalent vertex, coplanar merging and trihedral sign propagation prove convexity even with flat subdivisions; apply the dome theorem to the indicated base.",
                "triangular_bipyramid": "Each triangular mantle has supporting fan unfoldings at two of its three base edges; glue two such fans across a common supported edge."},
            "assumptions": "Embedded full-dimensional sphere; distinct vertices; positive-area convex planar faces; faces meet only in common cells; boundary contacts in the unfolding are permitted.",
            "status_limit": "Closure labels invoke universal mathematical unfolding proofs. An obstruction witness proves existence of an ununfoldable realization, not failure for every realization. Open means neither result is supplied. Lean remains uncompiled."},
        "label_conventions": {
            "faces": "Complete original boundary vertex cycles; rotation and reversal do not change a boundary code.",
            "vertex_rotations": "Complete incident-face cycles, one per vertex, canonical up to reversal.",
            "dual": "Vertex i is source face i; face j is the rotation around source vertex j.",
            "permutations": "Each source candidate's vertex/face indices map to the named representative's indices."},
        "totals": {"source_candidates": len(candidates), "dual_candidates": 301,
                   "original_candidates": 44, "branch_intersection": 31,
                   "distinct_types": len(records), "closed_types": len(closed),
                   "obstructed_types": len(obstructed),
                   "open_types": len(records) - len(closed) - len(obstructed),
                   "closed_class_counts": dict(sorted(classes.items()))},
        "families": [{"V": v, "E": e, "F": f, "types": count,
                      "closed": closed_counts[v, e, f],
                      "obstructed": obstructed_counts[v, e, f],
                      "open": count - closed_counts[v, e, f] - obstructed_counts[v, e, f]}
                     for (v, e, f), count in sorted(family_counts.items())],
        "records": records, "source_witnesses": witnesses,
    }


def archive(data):
    payload = json.dumps(data, sort_keys=True, separators=(",", ":")).encode() + b"\n"
    buffer = io.BytesIO()
    with gzip.GzipFile(filename="", mode="wb", fileobj=buffer, mtime=0) as stream:
        stream.write(payload)
    return buffer.getvalue()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true", help="write the deterministic export")
    mode.add_argument("--check", action="store_true", help="check the saved export (default)")
    args = parser.parse_args()
    data = build()
    expected = archive(data)
    if args.write:
        OUTPUT.parent.mkdir(parents=True, exist_ok=True)
        OUTPUT.write_bytes(expected)
        print("Wrote", OUTPUT.relative_to(ROOT))
    else:
        require(OUTPUT.read_bytes() == expected, "Saved export differs from checked reconstruction")
        print("Verified", OUTPUT.relative_to(ROOT))
    print(json.dumps(data["totals"], sort_keys=True))
    print("Current minimum search:", json.dumps({k: v for k, v in
          data["current_minimum_search"].items() if not k.endswith("type_ids")},
          sort_keys=True))
    print("SHA256", hashlib.sha256(expected).hexdigest())
    print("All source-to-type bijections preserve edges, face cycles, and vertex rotations.")
    print("Geometric closure labels are mathematical-note results; no Lean build was run.")


if __name__ == "__main__":
    main()
