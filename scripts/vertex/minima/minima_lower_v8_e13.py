"""Explore strict-support Euler trails for the eleven V8/E13 complexes."""

from functools import lru_cache
from itertools import combinations, product
from collections import Counter
from pathlib import Path
import json


COMPLEXES = {
    1078: [(1, 2, 3, 4, 6, 7), (0, 1, 7, 5), (0, 5, 6, 4), (0, 3, 2), (0, 4, 3), (2, 1, 0), (6, 5, 7)],
    1080: [(5, 4, 3, 2, 1, 0), (0, 7, 6, 5), (7, 2, 3, 6), (3, 4, 6), (4, 5, 6), (7, 0, 1), (7, 1, 2)],
    1082: [(0, 1, 7, 6, 5), (7, 2, 3, 4, 6), (3, 2, 1, 0), (0, 4, 3), (0, 5, 4), (4, 5, 6), (7, 1, 2)],
    1083: [(6, 7, 2, 3, 5), (7, 6, 4, 0, 1), (0, 4, 3, 2), (2, 1, 0), (4, 5, 3), (4, 6, 5), (7, 1, 2)],
    1089: [(1, 2, 6, 5, 3), (0, 7, 6, 2), (4, 7, 0, 1), (7, 4, 5, 6), (2, 1, 0), (4, 1, 3), (4, 3, 5)],
    1091: [(0, 3, 5, 4, 2), (0, 6, 7, 3), (1, 2, 4, 6), (4, 5, 7, 6), (0, 1, 6), (2, 1, 0), (5, 3, 7)],
    1093: [(0, 5, 3, 6, 2), (4, 5, 0, 1), (4, 7, 6, 3), (7, 4, 1, 2), (2, 1, 0), (5, 4, 3), (7, 2, 6)],
    1095: [(1, 2, 7, 4, 3), (0, 6, 7, 2), (5, 0, 1, 3), (5, 4, 7, 6), (0, 5, 6), (2, 1, 0), (5, 3, 4)],
    1097: [(4, 7, 6, 5, 3), (0, 4, 3, 2), (1, 2, 3, 5), (7, 4, 0, 1), (2, 1, 0), (6, 1, 5), (6, 7, 1)],
    1101: [(0, 5, 7, 2), (1, 2, 7, 6), (4, 1, 6, 3), (4, 5, 0, 1), (5, 3, 6, 7), (2, 1, 0), (5, 4, 3)],
    1104: [(0, 7, 4, 3), (5, 2, 3, 4), (5, 6, 1, 2), (6, 7, 0, 1), (7, 6, 5, 4), (0, 3, 2), (2, 1, 0)],
}


def options(face):
    """Pairs plus forced nonextreme vertices; cyclicly chosen quadruples."""
    if len(face) == 3:
        return [(tuple(combinations(sorted(face), 2)), ())]
    out = []
    for triangle in combinations(face, 3):
        out.append((tuple(combinations(sorted(triangle), 2)),
                    tuple(sorted(set(face) - set(triangle)))))
    for a, b, c, d in combinations(face, 4):
        out.append((tuple(sorted((tuple(sorted((a, c))), tuple(sorted((b, d)))))), ()))
    return out


def solve(pairs, count_vertices=8, distinct=False):
    n = len(pairs)
    full = (1 << n) - 1
    trans = []
    for ps in pairs:
        mp = {v: [] for v in range(count_vertices)}
        for a, b in ps:
            mp[a].append(b)
            mp[b].append(a)
        trans.append(mp)

    @lru_cache(None)
    def rec(mask, v, used):
        if mask == full: return ()
        for i in range(n):
            if mask >> i & 1: continue
            for w in trans[i][v]:
                if distinct and used >> w & 1: continue
                suffix = rec(mask | 1 << i, w, (used | 1 << w) if distinct else 0)
                if suffix is not None: return ((i, v, w),) + suffix
        return None

    for v in range(count_vertices):
        found = rec(0, v, (1 << v) if distinct else 0)
        if found is not None: return found
    return None


def main():
    all_results = []
    for index, faces in COMPLEXES.items():
        opts = [options(f) for f in faces]
        bad = []
        counts = Counter()
        degree = Counter()
        for f in faces: degree.update(f)
        for models in product(*(range(len(o)) for o in opts)):
            chosen = [o[m] for o, m in zip(opts, models)]
            nonextreme = set(v for _, vs in chosen for v in vs)
            if len(nonextreme) > 4:
                counts['hull excluded'] += 1
                continue
            forced = Counter(v for _, vs in chosen for v in vs)
            # A nonextreme vertex of a simple polygon is reflex or flat only
            # for quadrilaterals. Do not apply the degree-three rule to a
            # larger face merely because its hull omits that vertex.
            reflex = Counter(v for f, (_, vs) in zip(faces, chosen)
                             if len(f) == 4 for v in vs)
            if any(reflex[v] > 1 and degree[v] == 3 for v in reflex):
                counts['degree3 excluded'] += 1
                continue
            path = solve([p for p, _ in chosen])
            if path is None:
                counts['unresolved'] += 1
                bad.append(models)
            else:
                counts['Euler trail'] += 1
        print(index, dict(counts), 'first unresolved', bad[:8], flush=True)
        all_results.append({'type': index, 'faces': faces,
                            'counts': counts, 'unresolved': bad})
    (Path(__file__).resolve().parents[3]/"data"/"vertex"/"minima"/'minima_lower_v8_e13_results.json').write_text(
        json.dumps(all_results, indent=2) + '\n')


if __name__ == '__main__':
    main()
