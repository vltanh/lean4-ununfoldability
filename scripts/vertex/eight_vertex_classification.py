"""Replay the printed T8 orbit and relabeling witnesses without search."""
import json
from itertools import combinations
from pathlib import Path

data = json.loads((Path(__file__).resolve().parents[2] / "data/vertex/eight_vertex_classification.json").read_text())
bases = {r["id"]: r for r in data["sources"]}
targets = {r["id"]: {tuple(t) for t in r["faces"]} for r in data["targets"]}


def graph(tt):
    edges = {tuple(sorted(e)) for t in tt for e in combinations(t, 2)}
    verts = set(v for e in edges for v in e)
    nbr = {v: {w for e in edges if v in e for w in e if w != v} for v in verts}
    return edges, nbr


def image(tt, p):
    return {tuple(sorted(p[v] for v in t)) for t in tt}


def orbit(item, gens):
    seen, pending = {tuple(item)}, [tuple(item)]
    while pending:
        t = pending.pop()
        for p in gens:
            q = tuple(sorted(p[v] for v in t))
            if q not in seen:
                seen.add(q)
                pending.append(q)
    return seen


outputs = set()
for sid, source in bases.items():
    tt = {tuple(t) for t in source["faces"]}
    ee, nbr = graph(tt)
    gens = source["generators"]
    assert all(sorted(p) == list(range(7)) and image(tt, p) == tt for p in gens)
    assert len(tt) == 10 and len(ee) == 15
    eligible = set()
    degree3 = {v for v in nbr if len(nbr[v]) == 3}
    for e in ee:
        incident = [t for t in tt if set(e) <= set(t)]
        assert len(incident) == 2
        opposite = {v for t in incident for v in t if v not in e}
        if degree3 <= opposite:
            eligible.add(e)

    for key, universe in [("face_insertions", tt), ("eligible_edge_splits", eligible)]:
        covered = set()
        for row in [r for r in data[key] if r["source"] == sid]:
            listed = {tuple(t) for t in row["orbit"]}
            representative = tuple(row["orbit"][0])
            assert listed == orbit(representative, gens)
            assert not covered & listed
            covered |= listed
            if key == "face_insertions":
                result = (tt - {representative}) | {
                    tuple(sorted((a, b, 7))) for a, b in combinations(representative, 2)}
            else:
                a, c = representative
                inc = {t for t in tt if set(representative) <= set(t)}
                opposite = [v for t in sorted(inc) for v in t if v not in representative]
                b, d = opposite
                result = (tt - inc) | {
                    tuple(sorted((u, v, 7))) for u, v in [(a,b),(b,c),(c,d),(d,a)]}
                assert min(len(n) for n in graph(result)[1].values()) >= 4
            p = row["permutation"]
            assert sorted(p) == list(range(8))
            assert image(result, p) == targets[row["target"]]
            outputs.add(row["target"])
        assert covered == universe, (sid, key)

assert outputs == set(range(1,15))
invariants = []
for target, tt in targets.items():
    ee, nbr = graph(tt)
    assert len(tt) == 12 and len(ee) == 18 and len(nbr) == 8
    degree3 = [v for v in nbr if len(nbr[v]) == 3]
    inv = (tuple(sorted(map(len, nbr.values()))),
           tuple(sorted(len(nbr[a] & nbr[b]) for a,b in combinations(degree3,2))))
    invariants.append(inv)
assert len(set(invariants)) == 14
print("Verified 16 complete face orbits, 4 complete eligible edge orbits, "
      "20 relabeling witnesses, and 14 distinct target invariants.")
