#!/usr/bin/env python3
"""Exactly replay the archived positive search certificates, without solving.

Uses only the Python standard library.  All geometric predicates use integers
or Fractions.  Supporting pairs are recomputed from the extrema in every
boundary-edge normal direction; these give every weak supporting pair of a
convex polygon, including its marked flat corners.  The recorded Euler trails
are checked as support transversals, not asserted to be already uncrossed.

This verifies the recorded certificates and planar convex faces.  It does not
replace the source constructions' proofs of embeddedness, or assert geometric
realizability for the two explicitly abstract batches.  In particular a closed
hinge selection is a witness for a necessary-condition relaxation, not itself
a vertex unfolding.

Run from any directory:
    python -S scripts/vertex/counterexample_search/replay_search.py
"""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
import gzip
import hashlib
import importlib.util
from itertools import combinations
import json
from math import lcm
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parents[3]
DATA = ROOT / "data/vertex/counterexample_search"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def rational(value):
    require(type(value) in (int, str, Fraction), "Nonexact coordinate")
    return Fraction(value)


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1],
            a[2] * b[0] - a[0] * b[2],
            a[0] * b[1] - a[1] * b[0])


def pair(a, b):
    require(a != b, "A supporting pair must have distinct labels")
    return frozenset((a, b))


def connected(vertices, edges):
    vertices = set(vertices)
    if not vertices:
        return False
    adjacency = defaultdict(set)
    for a, b in edges:
        adjacency[a].add(b)
        adjacency[b].add(a)
    start = next(iter(vertices))
    seen, todo = {start}, [start]
    while todo:
        for other in adjacency[todo.pop()] - seen:
            seen.add(other)
            todo.append(other)
    return seen == vertices


def surface_counts(points, faces):
    """Basic incidence sanity, including marked flat boundary vertices."""
    used, edges = set(), Counter()
    for face in faces:
        require(len(face) >= 3 and len(face) == len(set(face)),
                "Invalid original face cycle")
        used.update(face)
        edges.update(pair(a, b) for a, b in zip(face, face[1:] + face[:1]))
    require(used == set(points), "Unused or missing source vertex")
    require(set(edges.values()) == {2}, "Source edge does not have two faces")
    require(len(used) - len(edges) + len(faces) == 2,
            "Source incidence does not have Euler characteristic two")
    require(connected(used, edges), "Disconnected source incidence")
    return [len(used), len(edges), len(faces)]


def weak_pairs(points, face):
    """Independent exact convexity and full weak-support calculation."""
    coords = [tuple(rational(x) for x in points[v]) for v in face]
    require(all(len(p) == 3 for p in coords), "Expected 3D coordinates")
    require(len(coords) == len(set(coords)), "Coincident marked face corners")
    # Clear denominators per face; homogeneous predicates are unchanged.
    denominator = lcm(*(x.denominator for p in coords for x in p))
    coords = [tuple(x.numerator * (denominator // x.denominator) for x in p)
              for p in coords]
    origin = coords[0]
    normal = next((n for a, b in combinations(coords[1:], 2)
                   if any(n := cross(sub(a, origin), sub(b, origin)))), None)
    require(normal is not None, "Zero-area original face")
    require(all(dot(normal, sub(p, origin)) == 0 for p in coords),
            "Nonplanar original face")
    signs, result = set(), set()
    for a, b in zip(coords, coords[1:] + coords[:1]):
        edge = sub(b, a)
        require(any(edge), "Zero-length boundary edge")
        direction = cross(normal, edge)
        values = [dot(direction, p) for p in coords]
        low, high = min(values), max(values)
        require(low < high, "Degenerate boundary support direction")
        for p in coords:
            value = dot(normal, cross(edge, sub(p, a)))
            if value:
                signs.add(value > 0)
        result.update(pair(face[i], face[j])
                      for i, x in enumerate(values) if x == low
                      for j, y in enumerate(values) if y == high)
    require(len(signs) == 1, "Nonconvex or invalid face boundary")
    require(result, "No positive-width supporting pair")
    return result


def geometry_supports(points, faces):
    exact_points = [tuple(rational(x) for x in p) for p in points.values()]
    require(len(exact_points) == len(set(exact_points)),
            "Distinct source vertices have coincident coordinates")
    counts = surface_counts(points, faces)
    return [weak_pairs(points, face) for face in faces], counts


def recorded_supports(raw, computed):
    require(len(raw) == len(computed), "Wrong number of face support graphs")
    for saved, exact in zip(raw, computed):
        normalized = {pair(a, b) for a, b in saved}
        require(len(normalized) == len(saved) and normalized == exact,
                "Recorded weak supports differ from exact edge-normal extrema")


def euler_witness(faces, supports, witness):
    require(witness["status"] == "positive_exact_witness",
            "Record is not a positive support witness")
    selected = witness["selected"]
    require(len(selected) == len(faces), "Wrong number of selected face pairs")
    by_face, degree, edges = {}, Counter(), []
    for f, a, b in selected:
        require(type(f) is int and 0 <= f < len(faces) and f not in by_face,
                "Each face must contribute exactly one pair")
        require(pair(a, b) in supports[f], "Selected pair is unsupported")
        by_face[f] = pair(a, b)
        degree.update((a, b))
        edges.append((a, b))
    require(connected(degree, edges), "Disconnected selected support graph")
    require(sum(d % 2 for d in degree.values()) in (0, 2),
            "Selected support graph is not Eulerian or semi-Eulerian")
    trail = witness["trail"]
    require(len(trail) == len(faces), "Wrong Euler trail length")
    seen = set()
    for i, (f, a, b) in enumerate(trail):
        require(f in by_face and f not in seen and pair(a, b) == by_face[f],
                "Trail does not use the selected pair of every face once")
        require(i == 0 or trail[i - 1][2] == a, "Broken Euler trail hinge")
        seen.add(f)


def replay_refinements(data):
    # Import only the stdlib reconstruction module; never call its search.
    sys.dont_write_bytecode = True
    path = Path(__file__).parent / "refinements/search_refinements.py"
    spec = importlib.util.spec_from_file_location("refinement_coordinates", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    profiles = set()
    for number, record in enumerate(data["results"], 1):
        try:
            points, named = module.make(list(map(rational, record["lambda"])),
                                       list(map(rational, record["alpha"])))
            names, faces = list(named), list(named.values())
            support_list, counts = geometry_supports(points, faces)
            require(counts == record["counts"], "Wrong source incidence counts")
            supports = dict(zip(names, support_list))
            fingerprint = tuple(frozenset(supports[name]) for name in names)
            require(record["support_profile_duplicate"] == (fingerprint in profiles),
                    "Incorrect duplicate support-profile flag")
            profiles.add(fingerprint)
            require(record["status"] == "verified_support_chain", "Missing path")
            order, hinges = record["order"], record["hinges"]
            require(len(order) == len(names) and set(order) == set(names),
                    "Path does not use each face once")
            require(len(hinges) == len(names) - 1 == len(set(hinges)),
                    "Path hinges are not distinct")
            for i, vertex in enumerate(hinges):
                require(vertex in named[order[i]] and vertex in named[order[i + 1]],
                        "Path hinge is not a source incidence")
            for i in range(1, len(order) - 1):
                require(pair(hinges[i - 1], hinges[i]) in supports[order[i]],
                        "Internal path face has unsupported ports")
        except (ValueError, KeyError, TypeError) as error:
            raise ValueError(f"Refinement {number}: {error}") from error
    require(len(data["results"]) == data["valid"], "Wrong refinement count")
    require(len(profiles) == data["distinct_support_profiles"],
            "Wrong number of refinement support profiles")
    return len(data["results"]), len(profiles)


def replay_geometric(records, kind):
    total, skipped = 0, Counter()
    for number, record in enumerate(records, 1):
        try:
            if kind == "rectangle_originals" and record["status"] != "positive_exact_witness":
                require(record["status"] == "invalid_voxel_boundary",
                        "Unexpected unverified rectangle record")
                skipped[record["status"]] += 1
                continue
            faces = record["faces"]
            if kind == "projective_zonohedra":
                c, k = tuple(map(rational, record["c"])), rational(record["k"])
                source = [tuple(map(rational, p)) for p in record["source_vertices"]]
                denominators = [k + dot(c, p) for p in source]
                require(all(d > 0 for d in denominators),
                        "Projective transformation crosses its pole")
                coords = [tuple(x / d for x in p) for p, d in zip(source, denominators)]
            else:
                coords = record["points" if kind == "rectangle_originals" else "vertices"]
            points = {i: tuple(map(rational, p)) for i, p in enumerate(coords)}
            supports, counts = geometry_supports(points, faces)
            recorded_supports(record["supports"], supports)
            witness = record["support_result"] if kind == "rectangle_originals" else record
            euler_witness(faces, supports, witness)
            if kind == "rectangle_originals":
                require(record["cell_complex_valid"], "Invalid rectangle incidence")
                require(counts == [record["validation"][key] for key in ("V", "E", "F")],
                        "Wrong rectangle incidence counts")
            total += 1
        except (ValueError, KeyError, TypeError) as error:
            raise ValueError(f"{kind} record {number}: {error}") from error
    return total, dict(skipped)


def replay_abstract(records):
    for number, record in enumerate(records, 1):
        try:
            faces, pivots = record["faces"], record["pivots"]
            require(len(faces) == len(pivots), "Missing quadrilateral model")
            supports = []
            for face, pivot in zip(faces, pivots):
                require(len(face) == len(set(face)) == 4 and pivot in range(4),
                        "Invalid abstract quadrilateral")
                supports.append({pair(face[0], face[2]), pair(face[1], face[3]),
                                 pair(face[pivot], face[(pivot + 1) % 4]),
                                 pair(face[pivot], face[(pivot - 1) % 4])})
            surface_counts(range(record["vertices"]), faces)
            recorded_supports(record["supports"], supports)
            euler_witness(faces, supports, record)
        except (ValueError, KeyError, TypeError) as error:
            raise ValueError(f"Abstract support record {number}: {error}") from error
    return len(records)


def replay_closed(records, source):
    require(len(records) == len(source), "Incomplete closed-hinge batch")
    cases, parity_failures = set(), 0
    for record in records:
        number = record["source_case"]
        try:
            require(1 <= number <= len(source) and number not in cases,
                    "Invalid or repeated source case")
            cases.add(number)
            original = source[number - 1]
            faces, wide = original["faces"], original["wide_edges"]
            require(len(faces) == len(wide), "Missing wide-corner marking")
            narrow = []
            for face, edge in zip(faces, wide):
                require(len(face) == len(set(face)), "Repeated face label")
                require(len(edge) == len(set(edge)) == 2 and set(edge) <= set(face),
                        "Invalid wide edge")
                require(pair(*edge) in {pair(a, b) for a, b in zip(face, face[1:] + face[:1])},
                        "Wide corners are not a boundary edge")
                narrow.append(set(face) - set(edge))
            canonical = [(a, b, v) for a, b in combinations(range(len(faces)), 2)
                         for v in faces[a] if v in faces[b]]
            indices = record["selected_indices"]
            require(len(indices) == len(set(indices)) and
                    all(type(i) is int and 0 <= i < len(canonical) for i in indices),
                    "Invalid closed-selection indices")
            selected = [canonical[i] for i in indices]
            require(selected == list(map(tuple, record["selected_hinges"])),
                    "Selected hinge triples do not match canonical indices")
            require(connected(range(len(faces)), ((a, b) for a, b, v in selected)),
                    "Disconnected closed hinge selection")
            dangerous_neighbors, selected_at = defaultdict(set), defaultdict(set)
            incidence = defaultdict(list)
            for f, face in enumerate(faces):
                for v in face:
                    incidence[v].append(f)
            for a, b, v in selected:
                selected_at[v].add(pair(a, b))
                if v in narrow[a] and v in narrow[b]:
                    dangerous_neighbors[a].add(b)
                    dangerous_neighbors[b].add(a)
            require(all(len(neighbors) <= 1 for neighbors in dangerous_neighbors.values()),
                    "Dangerous hinges have distinct neighbors at one face")
            for v, incident in incidence.items():
                for a, b, c in combinations(incident, 3):
                    present = sum(pair(x, y) in selected_at[v]
                                  for x, y in ((a, b), (a, c), (b, c)))
                    require(present != 2, "Same-source coincidence is not transitive")
            odd = [{"vertex": v, "degree": len(incidence[v]),
                    "narrow_count": sum(v in narrow[f] for f in incidence[v])}
                   for v in sorted(incidence)
                   if sum(v in narrow[f] for f in incidence[v]) % 2]
            require(odd == record["odd_narrow_vertices"], "Wrong guard-parity audit")
            require(record["passes_necessary_guard_parity"] == (not odd),
                    "Wrong guard-parity status")
            require(record["status"] == "exact_closed_relaxation_witness" and
                    record["same_source_transitivity_required"] is True,
                    "Record does not claim the closed relaxation")
            require(record["face_count"] == len(faces) and
                    record["hinge_count"] == len(canonical), "Wrong closed-instance counts")
            parity_failures += bool(odd)
        except (ValueError, KeyError, TypeError) as error:
            raise ValueError(f"Closed hinge record {number}: {error}") from error
    return len(records), parity_failures


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, default=DATA / "search_replays.json.gz")
    parser.add_argument("--manifest", type=Path, default=DATA / "manifest.json")
    args = parser.parse_args()
    manifest = json.loads(args.manifest.read_text())
    compressed = args.archive.read_bytes()
    raw = gzip.decompress(compressed)
    checksum = hashlib.sha256(compressed).hexdigest()
    require(checksum == manifest["archive"]["sha256"], "Archive SHA-256 mismatch")
    require(len(compressed) == manifest["archive"]["compressed_bytes"] and
            len(raw) == manifest["archive"]["uncompressed_bytes"], "Archive byte-count mismatch")
    archive = json.loads(raw)
    require(archive["format"] == "vertex-counterexample-search-v1", "Unknown archive format")
    records = archive["records"]
    require(set(records) == set(manifest["archive"]["record_keys"]), "Archive record-key mismatch")
    expected = {batch["name"]: batch for batch in manifest["batches"]}
    geometric = {}
    geometric["convex_refinements"], profiles = replay_refinements(records["refinements/results.json"])
    skipped = {}
    for kind, key in (("projective_zonohedra", "search/projective_zonohedra_results.json"),
                      ("star_frusta", "search/star_frustum_results.json"),
                      ("rectangle_originals", "orthogonal/results.json")):
        geometric[kind], omitted = replay_geometric(records[key], kind)
        if omitted:
            skipped[key] = omitted
    for name, count in geometric.items():
        require(count == expected[name]["valid"] == expected[name]["positive"],
                f"Manifest count mismatch for {name}")
    require(profiles == expected["convex_refinements"]["distinct_support_profiles"],
            "Manifest support-profile count mismatch")
    total = sum(geometric.values())
    require(total == manifest["valid_geometric_inputs_with_positive_certificates"],
            "Manifest geometric total mismatch")
    abstract = replay_abstract(records["search/abstract_quad_results.json"])
    require(abstract == expected["abstract_quad_support_models"]["assignments"] ==
            expected["abstract_quad_support_models"]["positive_relaxation_witnesses"],
            "Manifest abstract-model count mismatch")
    closed, failed_parity = 0, 0
    for suffix, source in (("original", "narrow_matching_results.json"),
                           ("stress", "narrow_matching_stress_results.json")):
        closed_records = records[f"search/transitive_matching_{suffix}_results.json"]
        require(all(r["source_file"] == source for r in closed_records),
                "Closed witness names the wrong source batch")
        count, failures = replay_closed(closed_records, records[f"search/{source}"])
        closed += count
        failed_parity += failures
    require(closed == expected["abstract_narrow_arc_maps"]["markings"] ==
            expected["abstract_narrow_arc_maps"]["positive_transitively_closed_witnesses"],
            "Manifest closed-witness count mismatch")
    require(failed_parity == closed and
            expected["abstract_narrow_arc_maps"]["all_markings_fail_required_guard_parity"],
            "Manifest guard-parity claim mismatch")
    print(json.dumps({
        "status": "all_requested_archived_witnesses_verified",
        "archive_sha256": checksum,
        "geometric_support_witnesses": {**geometric, "total": total},
        "refinement_support_profiles": profiles,
        "abstract_support_transversals": abstract,
        "transitively_closed_hinge_selections": closed,
        "closed_markings_failing_guard_parity": failed_parity,
        "skipped_invalid_geometry": skipped,
        "auxiliary_records_not_replayed": ["refinements/conflicts.json",
                                            "polygon_gadgets/rounded_circle_results.json"],
        "solver_called": False,
        "floating_point_geometry_used": False,
        "global_counterexample_claimed": False,
    }, indent=2))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, TypeError, OSError) as error:
        print(f"REPLAY FAILED: {error}", file=sys.stderr)
        raise SystemExit(1)
