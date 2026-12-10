"""Small explicit path covers of every V8/E13 support-model assignment."""

from functools import lru_cache
from itertools import product
from pathlib import Path
import json

from minima_lower_v8_e13 import COMPLEXES, options


def path_model_sets(faces, order, hinges):
    out = []
    for i, face in enumerate(faces):
        if len(face) == 3: continue
        pos = order.index(i)
        ends = []
        if pos: ends.append(hinges[pos - 1])
        if pos < 6: ends.append(hinges[pos])
        good = []
        for m, (pairs, _) in enumerate(options(face)):
            if len(ends) == 1:
                ok = ends[0] in {v for p in pairs for v in p}
            else:
                ok = tuple(sorted(ends)) in pairs
            if ok: good.append(m)
        out.append(tuple(good))
    return tuple(out)


def solve(faces, chosen, distinct=True):
    trans, available = [], []
    n = len(faces)
    full = (1 << n) - 1
    for ps in chosen:
        mp = {v: [] for v in range(8)}
        for a, b in ps: mp[a].append(b); mp[b].append(a)
        trans.append(mp)
        available.append({v for p in ps for v in p})

    @lru_cache(None)
    def rec(mask, v, used):
        for i in range(n):
            if mask >> i & 1: continue
            if mask | 1 << i == full:
                if v in available[i]: return ((i,), ())
                continue
            for w in trans[i][v]:
                if distinct and used >> w & 1: continue
                suffix = rec(mask | 1 << i, w, (used | 1 << w) if distinct else 0)
                if suffix is not None:
                    order, hinges = suffix
                    return ((i,) + order, (w,) + hinges)
        return None

    for i in range(n):
        for v in sorted(available[i]):
            suffix = rec(1 << i, v, (1 << v) if distinct else 0)
            if suffix is not None:
                order, hinges = suffix
                return ((i,) + order, (v,) + hinges)
    return None


def choose_cover(candidates, models):
    import numpy as np
    from scipy.optimize import milp, Bounds, LinearConstraint
    keys = list(candidates)
    a = np.array([[all(m in s for m, s in zip(model, sets))
                   for sets in keys] for model in models], dtype=float)
    uncovered = np.ones(len(models), dtype=bool)
    greedy = []
    while uncovered.any():
        gains = a[uncovered, :].sum(axis=0)
        i = int(gains.argmax())
        assert gains[i] > 0
        greedy.append(i)
        uncovered[a[:, i] > 0] = False
    for i in reversed(greedy[:]):
        rest = [j for j in greedy if j != i]
        if np.all(a[:, rest].sum(axis=1) > 0): greedy.remove(i)
    result = milp(np.ones(len(keys)), integrality=np.ones(len(keys)),
                  bounds=Bounds(0, 1),
                  constraints=LinearConstraint(a, 1, np.inf),
                  options={"time_limit": 10})
    inds = greedy
    if result.x is not None:
        solution = [i for i, x in enumerate(result.x) if x > .5]
        if len(solution) < len(inds): inds = solution
    assert np.all(a[:, inds].sum(axis=1) > 0)
    return [(keys[i], candidates[keys[i]]) for i in inds]


def enumerate_paths(faces):
    """One representative of each support rectangle, distinct hinges."""
    candidates = {}

    def rec(order, hinges, used):
        if len(order) == 7:
            if order[0] > order[-1]: return
            sets = path_model_sets(faces, order, hinges)
            path = (tuple(order), tuple(hinges))
            if sets not in candidates or path < candidates[sets]:
                candidates[sets] = path
            return
        for nxt in range(7):
            if nxt in order: continue
            for v in sorted((set(faces[order[-1]]) & set(faces[nxt])) - used):
                rec(order + [nxt], hinges + [v], used | {v})

    for start in range(7): rec([start], [], set())
    return candidates


def check(faces, rows):
    covered = set()
    for sets, (order, hinges) in rows:
        assert sorted(order) == list(range(7))
        assert len(hinges) == len(set(hinges)) == 6
        for i, v in enumerate(hinges):
            assert v in faces[order[i]] and v in faces[order[i + 1]]
        assert sets == path_model_sets(faces, list(order), hinges)
        covered.update(product(*sets))
    universe = set(product(*(range(len(options(f))) for f in faces if len(f) > 3)))
    assert covered == universe


def main():
    report = []
    for index, faces in COMPLEXES.items():
        opts = [options(f) for f in faces]
        models = list(product(*(range(len(o)) for o in opts if len(o) > 1)))
        candidates = enumerate_paths(faces)
        cover = choose_cover(candidates, models)
        check(faces, cover)
        print(index, 'candidates', len(candidates), 'cover', len(cover), flush=True)
        report.append({'type': index, 'faces': faces,
                       'paths': [{'models': sets, 'order': order, 'hinges': hinges}
                                 for sets, (order, hinges) in cover]})
    (Path(__file__).resolve().parents[3]/"data"/"vertex"/"minima"/'minima_lower_v8_e13_certificate.json').write_text(
        json.dumps(report, indent=2) + '\n')


def check_saved():
    path = (Path(__file__).resolve().parents[3]/"data"/"vertex"/"minima"/'minima_lower_v8_e13_certificate.json')
    certificate = json.loads(path.read_text())
    assert {c['type'] for c in certificate} == set(COMPLEXES)
    count = 0
    for c in certificate:
        assert [tuple(f) for f in c['faces']] == COMPLEXES[c['type']]
        rows = [(tuple(tuple(s) for s in r['models']),
                 (tuple(r['order']), tuple(r['hinges']))) for r in c['paths']]
        check(c['faces'], rows)
        count += len(rows)
    print(f'PASS: all 19,625 V8/E13 support assignments; {count} distinct-hinge paths.')


if __name__ == '__main__':
    import sys
    if '--check' in sys.argv: check_saved()
    else: main()
