#!/usr/bin/env python3
"""Check the 46-row hand-sized seven-vertex/two-deletion table.

Standard library only.  The mathematical proof that the five input
triangulations are exhaustive is in count-minima-catalogue.md.
"""

import itertools
import json
from pathlib import Path

from minima_graph_verify_certificate import (
    adjacency, check_map, edge, read_json, require, three_connected, verify_sphere,
)


def main():
    data = read_json("data/vertex/minima/minima_graph_dual7_certificate.json")
    targets = {record["id"]: record for record in data["targets"]}
    distinct_profiles = set()
    for record in targets.values():
        record["V"] = 7
        record["edge_set"] = set(map(tuple, record["edges"]))
        require(len(record["edge_set"]) == 13, "Wrong target size")
        require(three_connected(7, record["edge_set"]), "Target not 3-connected")
        verify_sphere(7, record["edge_set"], record["faces"], str(record["id"]))
        complement = set(itertools.combinations(range(7), 2)) - record["edge_set"]
        neighbors = adjacency(7, complement)
        profile = tuple(sorted(
            (len(neighbors[v]), tuple(sorted(len(neighbors[w]) for w in neighbors[v])))
            for v in range(7)
        ))
        require(profile not in distinct_profiles, "Targets have indistinguishable chosen invariants")
        distinct_profiles.add(profile)

    encountered = set()
    rows = 0
    for triangulation in data["triangulations"]:
        label = str(triangulation["id"])
        edges = set(map(tuple, triangulation["edges"]))
        require(len(edges) == 15, label + ": wrong edge count")
        verify_sphere(7, edges, triangulation["faces"], label)
        generators = triangulation["automorphism_generators"]
        group = {tuple(range(7))}
        for permutation in generators:
            require(sorted(permutation) == list(range(7)), label + ": nonpermutation")
            require({edge(permutation[u], permutation[v]) for u, v in edges} == edges,
                    label + ": not an automorphism")
        pending = list(group)
        while pending:
            current = pending.pop()
            for permutation in generators:
                product = tuple(permutation[current[v]] for v in range(7))
                if product not in group:
                    group.add(product)
                    pending.append(product)

        eligible = set()
        for pair in itertools.combinations(sorted(edges), 2):
            remaining = edges.difference(pair)
            if min(map(len, adjacency(7, remaining))) >= 3:
                eligible.add(pair)
        require(len(eligible) == triangulation["eligible_pairs"], label + ": eligible count")
        covered = set()
        for row in triangulation["orbits"]:
            rows += 1
            removed = tuple(map(tuple, row["removed"]))
            require(removed in eligible, label + ": ineligible row")
            orbit = {
                tuple(sorted(edge(p[u], p[v]) for u, v in removed))
                for p in group
            }
            require(len(orbit) == row["orbit_size"], label + ": wrong orbit size")
            require(not covered.intersection(orbit), label + ": repeated orbit")
            covered.update(orbit)
            remaining = edges.difference(removed)
            if "target" in row:
                target = targets[row["target"]]
                check_map(7, remaining, target, row["map"], label)
                encountered.add(row["target"])
            else:
                cut = set(row["cut"])
                require(len(cut) <= 2, label + ": oversized cut")
                neighbors = adjacency(7, remaining)
                allowed = set(range(7)) - cut
                reached = {min(allowed)}
                while True:
                    larger = (reached | set().union(*(neighbors[v] for v in reached))) - cut
                    if larger == reached:
                        break
                    reached = larger
                require(reached != allowed, label + ": false separating-set witness")
        require(covered == eligible, label + ": omitted edge-pair orbit")
    require(encountered == set(targets), "Target coverage")
    print(f"Verified {rows} complete deletion orbits from five triangulations.")
    print(f"Exactly {len(targets)} listed target representatives cover every 7-vertex/13-edge polyhedral graph.")
    print("Exhaustiveness of the five input triangulations has a separate hand proof.")


if __name__ == "__main__":
    main()
