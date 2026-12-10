#!/usr/bin/env python3
"""Independently check the finite incidence-census exhaustiveness certificate.

Uses ONLY the Python standard library: no NetworkX, graph atlas, isomorphism
search, SAT solver, or generator imports.  Every isomorphism is supplied as
a vertex permutation and checked directly.  The mathematical coverage step
uses Wagner's flip-connectivity theorem and completion to a triangulation.

This verifies coverage and validity, not pairwise nonisomorphism of entries.
Duplicates, if introduced, cannot invalidate the coverage conclusion.
"""

from collections import Counter, defaultdict, deque
import itertools
import gzip
import json
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_json(path):
    """Read a local plain certificate or its repository gzip counterpart."""
    path = Path(path)
    if path.exists():
        return json.loads(path.read_text())
    with gzip.open(str(path) + ".gz", "rt", encoding="utf-8") as stream:
        return json.load(stream)


def edge(u, v):
    return (u, v) if u < v else (v, u)


def adjacency(n, edges):
    result = [set() for _ in range(n)]
    for u, v in edges:
        result[u].add(v)
        result[v].add(u)
    return result


def three_connected(n, edges):
    neighbors = adjacency(n, edges)
    if any(len(row) < 3 for row in neighbors):
        return False
    for removed in itertools.combinations(range(n), 2):
        allowed = set(range(n)).difference(removed)
        start = min(allowed)
        reached = {start}
        queue = deque([start])
        while queue:
            v = queue.popleft()
            for w in neighbors[v] & allowed - reached:
                reached.add(w)
                queue.append(w)
        if reached != allowed:
            return False
    return True


def cyclic_key(cycle):
    cycle = list(cycle)
    return min(
        tuple(sequence[i:] + sequence[:i])
        for sequence in (cycle, cycle[::-1])
        for i in range(len(cycle))
    )


def verify_sphere(n, edges, faces, label):
    """Check a connected, orientable, closed polygonal surface of Euler number2."""
    require(n - len(edges) + len(faces) == 2, f"{label}: Euler characteristic")
    incidences = defaultdict(list)
    face_edges = []
    for index, face in enumerate(faces):
        require(len(face) >= 3 and len(set(face)) == len(face), f"{label}: face cycle")
        require(all(0 <= v < n for v in face), f"{label}: face vertex")
        perimeter = set()
        for i, u in enumerate(face):
            v = face[(i + 1) % len(face)]
            uv = edge(u, v)
            require(uv in edges, f"{label}: face edge absent")
            perimeter.add(uv)
            incidences[uv].append((index, 1 if u < v else -1))
        face_edges.append(perimeter)
    require(set(incidences) == edges, f"{label}: uncovered edge")
    require(all(len(rows) == 2 for rows in incidences.values()), f"{label}: edge valence")

    neighbors = adjacency(n, edges)
    for v in range(n):
        link = {w: set() for w in neighbors[v]}
        for face in faces:
            if v in face:
                i = face.index(v)
                a, b = face[i - 1], face[(i + 1) % len(face)]
                require(b not in link[a], f"{label}: repeated vertex-link edge")
                link[a].add(b)
                link[b].add(a)
        require(all(len(row) == 2 for row in link.values()), f"{label}: link valence")
        reached = {next(iter(link))}
        while True:
            larger = reached | set().union(*(link[w] for w in reached))
            if larger == reached:
                break
            reached = larger
        require(reached == set(link), f"{label}: disconnected vertex link")

    dual = [[] for _ in faces]
    for (f, a), (g, b) in incidences.values():
        dual[f].append((g, -a * b))
        dual[g].append((f, -a * b))
    orientations = {0: 1}
    queue = deque([0])
    while queue:
        f = queue.popleft()
        for g, ratio in dual[f]:
            sign = ratio * orientations[f]
            if g in orientations:
                require(orientations[g] == sign, f"{label}: nonorientable")
            else:
                orientations[g] = sign
                queue.append(g)
    require(len(orientations) == len(faces), f"{label}: disconnected face complex")
    for f, g in itertools.combinations(range(len(faces)), 2):
        common = set(faces[f]) & set(faces[g])
        require(len(common) <= 2, f"{label}: faces meet improperly")
        if len(common) == 2:
            uv = tuple(sorted(common))
            require(uv in face_edges[f] & face_edges[g], f"{label}: nonedge face intersection")


def check_map(n, transformed, target, mapping, label):
    require(sorted(mapping) == list(range(n)), f"{label}: not a permutation")
    require(target["V"] == n, f"{label}: changed order")
    image = {edge(mapping[u], mapping[v]) for u, v in transformed}
    require(image == target["edge_set"], f"{label}: false isomorphism witness")


def main():
    data = read_json("data/vertex/minima/minima_graph_closure_certificate.json")
    candidates = read_json("data/vertex/minima/minima_graph_catalogue.json")["graphs"]
    require(data["format"] == "minima-graph-closure-v1", "Unknown certificate format")
    records = data["graphs"]
    by_id = {record["id"]: record for record in records}
    require(len(by_id) == len(records), "Repeated graph identifier")
    candidate_by_id = {record["id"]: record for record in candidates}
    require(len(candidate_by_id) == len(candidates), "Repeated candidate identifier")
    levels = Counter()
    totals = Counter()

    for record in records:
        label, n, e = record["id"], record["V"], record["E"]
        require(n in (7, 8, 9), f"{label}: unexpected order")
        require(data["minimum_edges"][str(n)] <= e <= 3 * n - 6, f"{label}: unexpected size")
        edges = set(map(tuple, record["edges"]))
        require(len(edges) == len(record["edges"]) == e, f"{label}: duplicate/wrong edge count")
        require(all(0 <= u < v < n for u, v in edges), f"{label}: invalid edge")
        require(three_connected(n, edges), f"{label}: not 3-connected")
        verify_sphere(n, edges, record["faces"], label)
        record["edge_set"] = edges
        levels[(n, e)] += 1
    for n in (7, 8, 9):
        require(levels[(n, 3 * n - 6)] > 0, f"No initial triangulation at order{n}")

    used_candidates = Counter()
    for record in records:
        label, n, e = record["id"], record["V"], record["E"]
        edges, faces = record["edge_set"], record["faces"]
        flips = {edge(row[0], row[1]): row for row in record["flips"]}
        require(len(flips) == len(record["flips"]), f"{label}: repeated flip witness")
        expected_flips = set()
        if e == 3 * n - 6:
            require(all(len(face) == 3 for face in faces), f"{label}: nontriangular maximum")
            opposite = defaultdict(list)
            for face in faces:
                for i in range(3):
                    opposite[edge(face[i], face[(i + 1) % 3])].append(face[(i + 2) % 3])
            for uv, (a, b) in opposite.items():
                if edge(a, b) in edges:
                    continue
                expected_flips.add(uv)
                require(uv in flips, f"{label}: missing flip {uv}")
                u, v, x, y, target_id, mapping = flips[uv]
                require({x, y} == {a, b}, f"{label}: wrong flip diagonal")
                transformed = edges - {uv} | {edge(a, b)}
                target = by_id[target_id]
                require(target["E"] == e, f"{label}: flip changed edge count")
                check_map(n, transformed, target, mapping, label + " flip")
                totals["flips"] += 1
        require(set(flips) == expected_flips, f"{label}: surplus flip witness")

        deletions = {edge(row[0], row[1]): row for row in record["deletions"]}
        require(len(deletions) == len(record["deletions"]), f"{label}: repeated deletion witness")
        expected_deletions = set()
        if e > data["minimum_edges"][str(n)]:
            for uv in edges:
                transformed = edges - {uv}
                if not three_connected(n, transformed):
                    continue
                expected_deletions.add(uv)
                require(uv in deletions, f"{label}: missing deletion {uv}")
                u, v, target_id, mapping = deletions[uv]
                target = by_id[target_id]
                require(target["E"] == e - 1, f"{label}: wrong deletion size")
                check_map(n, transformed, target, mapping, label + " deletion")
                totals["deletions"] += 1
        require(set(deletions) == expected_deletions, f"{label}: surplus deletion witness")

        relevant = len(faces) >= 7 and sum(len(face) > 3 for face in faces) >= 3
        require(("candidate_id" in record) == relevant, f"{label}: incorrect candidate classification")
        if relevant:
            candidate_id = record["candidate_id"]
            target = candidate_by_id[candidate_id]
            target["edge_set"] = set(map(tuple, target["edges"]))
            mapping = record["candidate_map"]
            check_map(n, edges, target, mapping, label + " candidate")
            require(target["E"] == e and target["F"] == len(faces), f"{label}: candidate counts")
            image_faces = {cyclic_key([mapping[v] for v in face]) for face in faces}
            require(image_faces == {cyclic_key(face) for face in target["faces"]}, f"{label}: candidate faces")
            require(target["face_sizes"] == sorted(map(len, faces)), f"{label}: candidate face sizes")
            used_candidates[candidate_id] += 1

    require(set(used_candidates) == set(candidate_by_id), "Candidate file is not exactly covered")
    require(all(count == 1 for count in used_candidates.values()), "Candidate used multiple times")
    require(data["totals"] == {"graphs": len(records), **totals}, "Incorrect certificate totals")
    print("Verified finite census coverage and all explicit witnesses.")
    print(f"Graph records: {len(records)}; candidates: {len(candidates)}")
    print(f"Flip witnesses: {totals['flips']}; deletion witnesses: {totals['deletions']}")
    print("Triangulations:", {n: levels[(n, 3 * n - 6)] for n in (7, 8, 9)})
    print("Candidate counts:", dict(sorted(Counter((g["V"], g["E"]) for g in candidates).items())))
    print("Mathematical dependencies: Wagner flip connectivity; triangulation completion.")


if __name__ == "__main__":
    main()
