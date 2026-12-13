#!/usr/bin/env python3
"""Replay the normalized-star triangulation census without external packages.

This is an exact exploratory/source-data replay, not a Lean invocation.
The generic completeness proof has two ingredients: normalize the full star
of a maximum-degree vertex, then extend the first boundary edge.  In a
connected target triangulation that edge has a unique uninserted incident
triangle.  No diagonal-flip connectivity theorem is used by this search.
"""

from argparse import ArgumentParser
from collections import defaultdict
from dataclasses import dataclass, field
from itertools import combinations
import gzip
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parents[3]
DATA = ROOT / "data/vertex/minima/minima_normalized_triangulations.json.gz"


@dataclass
class SearchNode:
    boundary_edge: tuple[int, int] | None = None
    children: dict[int, "SearchNode"] = field(default_factory=dict)
    size: int = 1


def normalized_search(n, d, root=None, leaves=None):
    """Search from the star of vertex 0.  When `leaves` is a list, every closed
    complex reached by the search is appended to it in search order."""
    edge_count, degree, faces = {}, [0] * n, []
    nodes, completions = 0, []

    def add(triangle, delta):
        for u, v in combinations(triangle, 2):
            old = edge_count.get((u, v), 0)
            new = old + delta
            if old == 0:
                degree[u] += 1
                degree[v] += 1
            if new == 0:
                degree[u] -= 1
                degree[v] -= 1
                del edge_count[u, v]
            else:
                edge_count[u, v] = new

    for i in range(1, d + 1):
        triangle = tuple(sorted((0, i, 1 if i == d else i + 1)))
        faces.append(triangle)
        add(triangle, 1)

    def valid_vertex_links():
        for v in range(n):
            link = defaultdict(set)
            for triangle in faces:
                if v in triangle:
                    a, b = (x for x in triangle if x != v)
                    link[a].add(b)
                    link[b].add(a)
            if not link or any(len(row) != 2 for row in link.values()):
                return False
            reached = {next(iter(link))}
            todo = list(reached)
            while todo:
                u = todo.pop()
                for w in link[u] - reached:
                    reached.add(w)
                    todo.append(w)
            if reached != set(link):
                return False
        return True

    def visit(node):
        nonlocal nodes
        nodes += 1
        boundary = [e for e, count in edge_count.items() if count == 1]
        if not boundary:
            if leaves is not None:
                leaves.append(list(faces))
            if len(faces) == 2 * n - 4 and valid_vertex_links():
                completions.append(tuple(sorted(faces)))
            return
        if len(faces) >= 2 * n - 4:
            return
        u, v = min(boundary)
        if node is not None:
            node.boundary_edge = u, v
        for w in range(1, n):
            if w in (u, v):
                continue
            triangle = tuple(sorted((u, v, w)))
            if triangle in faces:
                continue
            other_edges = [tuple(sorted((u, w))), tuple(sorted((v, w)))]
            if any(edge_count.get(e, 0) >= 2 for e in other_edges):
                continue
            increase = defaultdict(int)
            for a, b in other_edges:
                if (a, b) not in edge_count:
                    increase[a] += 1
                    increase[b] += 1
            if any(degree[a] + change > d for a, change in increase.items()):
                continue
            faces.append(triangle)
            add(triangle, 1)
            child = SearchNode() if node is not None else None
            visit(child)
            if node is not None:
                node.children[w] = child
                node.size += child.size
            add(triangle, -1)
            faces.pop()

    visit(root)
    assert len(completions) == len(set(completions))
    return nodes, completions


def replay():
    data = json.loads(gzip.decompress(DATA.read_bytes()))
    targets = {g["id"]: g for g in data["targets"]}
    witnesses = defaultdict(dict)
    for row in data["witnesses"]:
        n, d = row["n"], row["d"]
        faces = tuple(tuple(t) for t in row["faces"])
        assert all(tuple(sorted(t)) == t and len(set(t)) == 3 for t in faces)
        assert sorted(row["permutation"]) == list(range(n))
        target = targets[row["target"]]
        assert target["V"] == n
        image = {tuple(sorted(row["permutation"][v] for v in t)) for t in faces}
        assert image == {tuple(sorted(t)) for t in target["faces"]}
        assert faces not in witnesses[n, d]
        witnesses[n, d][faces] = row
    nodes = leaves = 0
    for n in range(4, 10):
        # Sum(degrees) = 6*n-12, so maximum degree is at least this ceiling.
        for d in range((6 * n - 12 + n - 1) // n, n):
            count, completions = normalized_search(n, d)
            assert set(completions) == set(witnesses[n, d]), (n, d)
            stated = next(r for r in data["counts"] if r["n"] == n and r["d"] == d)
            assert (count, len(completions)) == (stated["nodes"], stated["leaves"])
            nodes += count
            leaves += len(completions)
    return {"partial_states": nodes, "labeled_completions": leaves,
            "target_types": len(targets), "orders": [4, 5, 6, 7, 8, 9]}


def main():
    ArgumentParser(description=__doc__).parse_args()
    print(json.dumps(replay(), sort_keys=True))


if __name__ == "__main__":
    main()
