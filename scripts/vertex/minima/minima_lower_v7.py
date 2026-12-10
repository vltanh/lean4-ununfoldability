"""Generate/check finite strict-support strip certificates for V=7,E=12.

This is a discovery and auditing aid, not a premise of the pen-and-paper proof.
The geometric proof uses the explicit path/model table in the companion note.
"""

from itertools import combinations, product
import json
from pathlib import Path


COMPLEXES = {
    993: [(0, 4, 2, 5), (1, 5, 2, 3), (2, 4, 6, 3),
          (0, 5, 6), (0, 6, 4), (1, 3, 6), (1, 6, 5)],
    997: [(0, 3, 2, 4), (1, 5, 2, 3), (1, 6, 4, 5),
          (0, 4, 6), (0, 6, 3), (1, 3, 6), (2, 5, 4)],
    999: [(0, 3, 4, 6), (0, 6, 1, 5), (1, 2, 4, 5),
          (0, 5, 3), (1, 6, 2), (2, 6, 4), (3, 5, 4)],
    1005: [(0, 4, 2, 6), (0, 6, 1, 3), (1, 6, 2, 5),
           (0, 3, 4), (1, 5, 3), (2, 4, 5), (3, 5, 4)],
    1006: [(0, 1, 6, 5), (0, 5, 3, 4), (1, 4, 3, 6),
           (0, 4, 1), (2, 3, 5), (2, 5, 6), (2, 6, 3)],
}


def options(face):
    """Model 0: two diagonals. Model i+1: omit face[i]."""
    if len(face) == 3:
        return [set(combinations(sorted(face), 2))]
    return [set(tuple(sorted(p)) for p in [(face[0], face[2]),
                                           (face[1], face[3])])] + [
        set(combinations(sorted(set(face) - {v}), 2)) for v in face
    ]


MODELS = list(product(range(5), repeat=3))


def path_model_sets(faces, order, hinges):
    sets = []
    for i in range(3):
        pos = order.index(i)
        endpoints = []
        if pos: endpoints.append(hinges[pos - 1])
        if pos < 6: endpoints.append(hinges[pos])
        good = []
        for t, pairs in enumerate(options(faces[i])):
            if len(endpoints) == 1:
                valid = endpoints[0] in {v for p in pairs for v in p}
            else:
                valid = tuple(sorted(endpoints)) in pairs
            if valid: good.append(t)
        sets.append(tuple(good))
    return tuple(sets)


def enumerate_paths(faces):
    """Return one path for each distinct rectangular model coverage."""
    candidates = {}

    def rec(order, hinges, used):
        if len(order) == 7:
            if order[0] > order[-1]: return
            sets = path_model_sets(faces, order, hinges)
            if all(sets):
                candidate = (tuple(order), tuple(hinges))
                if sets not in candidates or candidate < candidates[sets]:
                    candidates[sets] = candidate
            return
        for nxt in range(7):
            if nxt in order: continue
            for v in sorted(set(faces[order[-1]]) & set(faces[nxt]) - used):
                rec(order + [nxt], hinges + [v], used | {v})

    for start in range(7):
        rec([start], [], set())
    return candidates


def select_cover(candidates):
    import numpy as np
    from scipy.optimize import milp, Bounds, LinearConstraint
    rows = list(candidates)
    coverage = np.array([[all(t in s for t, s in zip(model, sets))
                          for sets in rows] for model in MODELS], dtype=float)
    result = milp(np.ones(len(rows)), integrality=np.ones(len(rows)),
                  bounds=Bounds(0, 1),
                  constraints=LinearConstraint(coverage, 1, np.inf),
                  options={"time_limit": 30})
    assert result.x is not None
    indices = [i for i, x in enumerate(result.x) if x > .5]
    assert np.all(coverage[:, indices].sum(axis=1) >= 1)
    return [(rows[i], candidates[rows[i]]) for i in indices]


def check(faces, rows):
    covered = set()
    for sets, (order, hinges) in rows:
        assert sorted(order) == list(range(7))
        assert len(hinges) == len(set(hinges)) == 6
        for i, v in enumerate(hinges):
            assert v in faces[order[i]] and v in faces[order[i + 1]]
        assert sets == path_model_sets(faces, list(order), hinges)
        covered.update(product(*sets))
    assert covered == set(MODELS)


def main():
    certificate = []
    for index, faces in COMPLEXES.items():
        candidates = enumerate_paths(faces)
        selected = select_cover(candidates)
        check(faces, selected)
        print(index, "rectangles", len(candidates), "paths", len(selected))
        for sets, (order, hinges) in selected:
            print(" ", sets, order, hinges)
        certificate.append({"type": index, "faces": faces,
                            "paths": [{"models": sets, "order": order,
                                       "hinges": hinges}
                                      for sets, (order, hinges) in selected]})
    out = (Path(__file__).resolve().parents[3]/"data"/"vertex"/"minima"/"minima_lower_v7_certificate.json")
    out.write_text(json.dumps(certificate, indent=2) + "\n")


def check_saved():
    path = (Path(__file__).resolve().parents[3]/"data"/"vertex"/"minima"/"minima_lower_v7_certificate.json")
    certificate = json.loads(path.read_text())
    assert {c['type'] for c in certificate} == set(COMPLEXES)
    for c in certificate:
        assert [tuple(f) for f in c['faces']] == COMPLEXES[c['type']]
        rows = [(tuple(tuple(s) for s in r['models']),
                 (tuple(r['order']), tuple(r['hinges']))) for r in c['paths']]
        check(c['faces'], rows)
    print('PASS: all 625 V7 support assignments; 32 distinct-hinge paths.')


if __name__ == "__main__":
    import sys
    if '--check' in sys.argv: check_saved()
    else: main()
