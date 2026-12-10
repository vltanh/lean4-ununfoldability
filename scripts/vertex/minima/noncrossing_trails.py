"""Construct and independently check locally noncrossing support trails.

Only the Python standard library is used.  This module supplies untrusted
finite witnesses for Lean to check; its algorithms are not proof premises.
Face cycles determine each vertex's link.  A converted trail uses exactly
the same unordered pair in every original face, so all original support
boxes remain valid.

The local checker certifies a rotation system and noninterlacing transition
pairs.  It does not interpret that rotation system as an embedded surface or
prove that the resulting vertex connections are valid topological cuts.
"""

from __future__ import annotations

from itertools import combinations
from typing import Sequence


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def _pair(a: int, b: int) -> tuple[int, int]:
    return (a, b) if a < b else (b, a)


def _local_data(vertices: int, faces: Sequence[Sequence[int]]):
    """Return incident face lists and each face's two rays at a vertex."""
    _require(type(vertices) is int and vertices >= 0, "Invalid vertex count")
    incident = [[] for _ in range(vertices)]
    rays = [{} for _ in range(vertices)]
    for f, cycle in enumerate(faces):
        _require(len(cycle) >= 3, f"Face {f} has fewer than three vertices")
        _require(all(type(v) is int and 0 <= v < vertices for v in cycle),
                 f"Face {f} has an out-of-range vertex")
        _require(len(set(cycle)) == len(cycle), f"Face {f} repeats a vertex")
        for i, v in enumerate(cycle):
            incident[v].append(f)
            rays[v][f] = {cycle[i - 1], cycle[(i + 1) % len(cycle)]}
    return incident, rays


def _validate_rotations(vertices: int, faces: Sequence[Sequence[int]],
                        rotations: Sequence[Sequence[int]]) -> None:
    incident, rays = _local_data(vertices, faces)
    _require(len(rotations) == vertices, "Wrong number of vertex rotations")
    for v, rotation in enumerate(rotations):
        _require(len(rotation) >= 3, f"Vertex {v} has a short link cycle")
        _require(all(type(f) is int for f in rotation),
                 f"Vertex {v} has a nonintegral face label")
        _require(sorted(rotation) == incident[v],
                 f"Vertex {v} does not list its incident faces exactly once")
        actual = {_pair(f, rotation[(i + 1) % len(rotation)])
                  for i, f in enumerate(rotation)}
        expected = {_pair(f, h) for f, h in combinations(incident[v], 2)
                    if rays[v][f] & rays[v][h]}
        _require(actual == expected, f"Vertex {v} has an incorrect link cycle")


def check_rotations(vertices: int, faces: Sequence[Sequence[int]],
                    rotations: Sequence[Sequence[int]]) -> bool:
    """Check exact local link cycles, in either orientation and any rotation."""
    try:
        _validate_rotations(vertices, faces, rotations)
        return True
    except (ValueError, TypeError, IndexError, KeyError):
        return False


def vertex_rotations(vertices: int, faces: Sequence[Sequence[int]]) -> list[list[int]]:
    """Derive canonical cyclic orders of incident faces from original cycles.

    Each list starts at its least face label and takes the lexicographically
    smaller orientation.  Disconnected or nonsimple vertex links are rejected.
    No globally consistent face orientation is required.
    """
    incident, rays = _local_data(vertices, faces)
    rotations = []
    for v in range(vertices):
        spokes: dict[int, list[int]] = {}
        for f in incident[v]:
            for w in rays[v][f]:
                spokes.setdefault(w, []).append(f)
        _require(len(spokes) >= 3, f"Vertex {v} has fewer than three edge rays")
        _require(all(len(fs) == 2 and fs[0] != fs[1] for fs in spokes.values()),
                 f"Vertex {v} has a ray outside two distinct faces")
        adjacent = {f: set() for f in incident[v]}
        for f, h in spokes.values():
            adjacent[f].add(h)
            adjacent[h].add(f)
        _require(all(len(ns) == 2 for ns in adjacent.values()),
                 f"Vertex {v} does not have a simple two-regular link")
        start = min(incident[v])
        previous, current = start, min(adjacent[start])
        rotation = [start]
        while current != start:
            _require(current not in rotation, f"Vertex {v} has a malformed link")
            rotation.append(current)
            following = adjacent[current] - {previous}
            _require(len(following) == 1, f"Vertex {v} has a branching link")
            previous, current = current, next(iter(following))
        _require(len(rotation) == len(incident[v]),
                 f"Vertex {v} has a disconnected link")
        rotations.append(rotation)
    _validate_rotations(vertices, faces, rotations)
    return rotations


def _selected_pairs(vertices: int, faces: Sequence[Sequence[int]],
                    trail: Sequence[Sequence[int]]) -> dict[int, tuple[int, int]]:
    _require(len(trail) == len(faces), "Trail has the wrong number of faces")
    pairs = {}
    previous_exit = None
    for row in trail:
        _require(len(row) == 3 and all(type(x) is int for x in row),
                 "Malformed trail step")
        f, a, b = row
        _require(0 <= f < len(faces), "Trail face is out of range")
        _require(f not in pairs, "Trail repeats a face")
        _require(0 <= a < vertices and 0 <= b < vertices and a != b,
                 "Trail has invalid or equal ports")
        _require(a in faces[f] and b in faces[f], "Trail port is outside its face")
        _require(previous_exit is None or previous_exit == a,
                 "Trail steps are not consecutive")
        pairs[f] = _pair(a, b)
        previous_exit = b
    return pairs


def _noncrossing(rotations: Sequence[Sequence[int]],
                 trail: Sequence[Sequence[int]]) -> bool:
    transitions = [[] for _ in rotations]
    positions = [{f: i for i, f in enumerate(rotation)} for rotation in rotations]
    for first, second in zip(trail, trail[1:]):
        v = first[2]
        transitions[v].append(_pair(positions[v][first[0]], positions[v][second[0]]))
    for at_vertex in transitions:
        endpoints = [i for pair in at_vertex for i in pair]
        if len(set(endpoints)) != len(endpoints):
            return False
        for (a, b), (c, d) in combinations(at_vertex, 2):
            if a < c < b < d or c < a < d < b:
                return False
    return True


def check_noncrossing(vertices: int, faces: Sequence[Sequence[int]],
                      rotations: Sequence[Sequence[int]],
                      trail: Sequence[Sequence[int]]) -> bool:
    """Check rotations, a spanning support trail's shape, and local pairings.

    This checks the finite incidence and transition properties only.  Whether
    each selected port pair is geometrically supported is checked separately.
    """
    try:
        _validate_rotations(vertices, faces, rotations)
        _selected_pairs(vertices, faces, trail)
        return _noncrossing(rotations, trail)
    except (ValueError, TypeError, IndexError, KeyError):
        return False


def noncrossing_trail(vertices: int, faces: Sequence[Sequence[int]],
                      trail: Sequence[Sequence[int]],
                      rotations: Sequence[Sequence[int]] | None = None) -> list[list[int]]:
    """Reorder/reverse a trail without changing any face's unordered ports.

    Start with consecutive local pairings.  When two trail components meet,
    switch adjacent halfedges from different components, preserving local
    noninterlacing.  Recompute the components after every switch and check
    that exactly one component disappears.  Finally extract and independently
    check the complete resulting trail and the unchanged per-face port map.
    """
    if rotations is None:
        rotations = vertex_rotations(vertices, faces)
    else:
        _validate_rotations(vertices, faces, rotations)
    pairs = _selected_pairs(vertices, faces, trail)
    _require(pairs, "Cannot convert an empty support graph")
    used = [[f for f in rotation if v in pairs[f]]
            for v, rotation in enumerate(rotations)]
    odd = [v for v, fs in enumerate(used) if len(fs) % 2]
    _require(len(odd) in (0, 2), "Support graph has incorrect Euler parity")

    partners: list[dict[int, int | None]] = []
    for fs in used:
        matching: dict[int, int | None] = {}
        offset = len(fs) % 2
        if offset:
            matching[fs[0]] = None
        for i in range(offset, len(fs), 2):
            matching[fs[i]], matching[fs[i + 1]] = fs[i + 1], fs[i]
        partners.append(matching)

    def components():
        parent = list(range(len(faces)))

        def root(f):
            while parent[f] != f:
                parent[f] = parent[parent[f]]
                f = parent[f]
            return f

        for matching in partners:
            for f, h in matching.items():
                if h is not None:
                    a, b = root(f), root(h)
                    parent[max(a, b)] = min(a, b)
        labels = [root(f) for f in range(len(faces))]
        return labels, len(set(labels))

    labels, count = components()
    while count > 1:
        switch = None
        for v, fs in enumerate(used):
            for i, f in enumerate(fs):
                h = fs[(i + 1) % len(fs)]
                if labels[f] != labels[h]:
                    switch = v, f, h
                    break
            if switch is not None:
                break
        _require(switch is not None, "Support graph is disconnected")
        v, f, h = switch
        pf, ph = partners[v][f], partners[v][h]
        _require(pf is not None or ph is not None,
                 "Two different open components meet at one vertex")
        partners[v][f], partners[v][h] = h, f
        if pf is None:
            partners[v][ph] = None
        elif ph is None:
            partners[v][pf] = None
        else:
            partners[v][pf], partners[v][ph] = ph, pf
        new_labels, new_count = components()
        _require(new_count == count - 1, "Switch did not merge exactly two components")
        labels, count = new_labels, new_count

    endpoints = [(v, f) for v, matching in enumerate(partners)
                 for f, h in matching.items() if h is None]
    _require(len(endpoints) in (0, 2), "Final pairing has incorrect endpoints")
    start = min(endpoints) if endpoints else (pairs[0][0], 0)
    v, f = start
    result = []
    visited = set()
    while True:
        _require(f not in visited, "Extracted trail repeats a face")
        visited.add(f)
        a, b = pairs[f]
        _require(v in (a, b), "Extraction reached the wrong endpoint")
        w = b if v == a else a
        result.append([f, v, w])
        following = partners[w][f]
        if following is None or (w, following) == start:
            break
        v, f = w, following
    _require(_selected_pairs(vertices, faces, result) == pairs,
             "Conversion changed a face's unordered port pair")
    _require(check_noncrossing(vertices, faces, rotations, result),
             "Converted trail failed independent noncrossing check")
    return result


def convert_with_rotations(vertices: int, faces: Sequence[Sequence[int]],
                           trail: Sequence[Sequence[int]]):
    """Convenience wrapper returning both finite witnesses for an exporter."""
    rotations = vertex_rotations(vertices, faces)
    return rotations, noncrossing_trail(vertices, faces, trail, rotations)


def verify_sources() -> dict[str, int]:
    """Replay every source support and residual witness without writing files."""
    import gzip
    import json
    from pathlib import Path

    data = Path(__file__).resolve().parents[3] / "data" / "vertex" / "minima"

    def read(name):
        path = data / name
        if path.exists():
            return json.loads(path.read_text())
        with gzip.open(str(path) + ".gz", "rt", encoding="utf-8") as source:
            return json.load(source)

    graphs = {g["id"]: g for g in read("minima_graph_catalogue.json")["graphs"]}
    rotations = {key: vertex_rotations(g["V"], g["faces"]) for key, g in graphs.items()}
    support_count = crossing_count = residual_count = 0
    visited = set()
    for kind in ("initial", "e14", "remaining"):
        for record in read(f"minima_support_{kind}_results.json"):
            key = record["id"]
            _require(key not in visited, "Repeated support record")
            visited.add(key)
            g, rotation = graphs[key], rotations[key]
            _require(record["faces"] == g["faces"], "Support record changed face cycles")
            for certificate in record["certificates"]:
                source = certificate["trail"]
                crossing_count += not check_noncrossing(g["V"], g["faces"], rotation, source)
                noncrossing_trail(g["V"], g["faces"], source, rotation)
                support_count += 1
    _require(visited == set(graphs), "Support records do not cover the candidate records")
    for name in ("minima_weak_refine_results.json", "minima_construction_flat_trails.json",
                 "minima_lower_e15_flat_trails.json"):
        for row in read(name):
            g, rotation = graphs[row["id"]], rotations[row["id"]]
            trails = ([w["trail"] for w in row["witnesses"]]
                      if "witnesses" in row else [row["trail"]])
            for source in trails:
                noncrossing_trail(g["V"], g["faces"], source, rotation)
                residual_count += 1
    return {"candidate_rotations": len(graphs), "support_trails": support_count,
            "crossing_source_trails": crossing_count, "residual_completion_trails": residual_count}


if __name__ == "__main__":
    print(verify_sources())
