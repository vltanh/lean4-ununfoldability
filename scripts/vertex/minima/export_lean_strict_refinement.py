#!/usr/bin/env python3
"""Export strict-hull residual trails as source, without running Lean."""

import gzip
import json
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path

from minima_verify_support_certificate import read_json
from minima_verify_residual_certificate import cyclic_support_graphs, normalize
from minima_lower_v8_e13 import solve
from noncrossing_trails import noncrossing_trail, check_noncrossing, vertex_rotations

ROOT = Path(__file__).resolve().parents[3]
DATA = ROOT / "data/vertex/minima"


@lru_cache(None)
def support_graphs(n):
    edges = list(combinations(range(n), 2))
    result = []
    for mask in range(1 << len(edges)):
        es = [e for i, e in enumerate(edges) if mask >> i & 1]
        if not es or set().union(*map(set, es)) != set(range(n)):
            continue
        if all(set(e) & set(f) or e[0] < f[0] < e[1] < f[1]
               or f[0] < e[0] < f[1] < e[1] for e, f in combinations(es, 2)):
            result.append(es)
    return result


def options(cycle, original):
    if original['kind'] != 'four_ports':
        return [normalize(original)]
    result = []
    for n in range(4, len(cycle) + 1):
        for hull in combinations(cycle, n):
            if not set(original['hull']) <= set(hull):
                continue
            graphs = cyclic_support_graphs(n) if n == 4 else support_graphs(n)
            for es in graphs:
                pairs = frozenset(tuple(sorted((hull[a], hull[b]))) for a, b in es)
                if set(map(tuple, original['pairs'])) <= pairs:
                    result.append((pairs, frozenset(cycle) - set(hull), hull))
    return result


def trail_source(trail):
    return '[' + ', '.join('⟨' + ', '.join(map(str, step)) + '⟩' for step in trail) + ']'


def main():
    graphs = {g['id']: g for g in read_json(DATA / 'minima_graph_catalogue.json')['graphs']}
    originals = {g['id']: g for g in read_json(DATA / 'minima_support_residuals.json')}
    rows = read_json(DATA / 'minima_weak_refine_results.json')
    out = 'module\n\npublic import Ununfoldability.Vertex.Minima.StrictRefinement\npublic import Ununfoldability.Vertex.Minima.ResidualData\n\n@[expose] public section\n\n/-! Literal direct trails for all larger-hull strict refinements.\nOld small-hull rows are retained by exact selected-model equality.\nAll kernel computations here are uncompiled proof expressions. -/\n\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\nnamespace Ununfoldability.Vertex.Minima.StrictRefinementData\n\nopen ResidualData\n\n'
    report = []
    for i, row in enumerate(rows):
        graph = graphs[row['id']]
        original = originals[row['id']]['failures'][row['failure_index']]
        choices = [options(c, m) for c, m in zip(graph['faces'], original['selected'])]
        rotations = vertex_rotations(graph['V'], graph['faces'])
        trails = set()
        small = large = 0
        for selected in product(*choices):
            if all(len(m[2]) <= 4 for m in selected):
                small += 1
                continue
            large += 1
            trail = solve([sorted(m[0]) for m in selected], graph['V'])
            assert trail is not None, (i, selected)
            trail = noncrossing_trail(graph['V'], graph['faces'], trail, rotations)
            assert check_noncrossing(graph['V'], graph['faces'], rotations, trail)
            assert all(tuple(sorted((a, b))) in selected[f][0] for f, a, b in trail)
            trails.add(tuple(map(tuple, trail)))
        name = f'residual{i:02d}'
        out += f'def {name}_trails : List Trail := [\n'
        out += ',\n'.join('  ' + trail_source(t) for t in sorted(trails)) + '\n]\n\n'
        out += f'theorem {name}_covered :\n    ∀ a ∈ assignmentsFor (strictRefinementTable {name}.incidence {name}.original),\n      StrictResidualCovered {name} {name}_rotations {name}_trails a := by\n  decide +kernel\n\n'
        report.append({'id': row['id'], 'failure': row['failure_index'], 'small_hull': small,
                       'large_hull': large, 'stored_trails': len(trails)})
    out += 'def trails : List (List Trail) := [' + ', '.join(f'residual{i:02d}_trails' for i in range(29)) + ']\n\n'
    out += 'def rotations : List VertexRotations := [' + ', '.join(f'residual{i:02d}_rotations' for i in range(29)) + ']\n\n'
    out += 'theorem all_covered (i : Fin 29)\n    (a : Assignment)\n    (ha : a ∈ assignmentsFor (strictRefinementTable\n      (ResidualData.entries.getD i.val default).incidence\n      (ResidualData.entries.getD i.val default).original)) :\n    StrictResidualCovered (ResidualData.entries.getD i.val default)\n      (rotations.getD i.val []) (trails.getD i.val []) a := by\n  fin_cases i\n'
    for i in range(29):
        out += f'  · exact residual{i:02d}_covered a ha\n'
    out += '\nend Ununfoldability.Vertex.Minima.StrictRefinementData\n'
    (ROOT / 'Ununfoldability/Vertex/Minima/StrictRefinementData.lean').write_text(out)
    payload = {'format': 'strict-refinement-replay-v1', 'rows': report,
               'large_hull_assignments': sum(r['large_hull'] for r in report),
               'small_hull_assignments': sum(r['small_hull'] for r in report)}
    (DATA / 'minima_strict_refinement.json.gz').write_bytes(
        gzip.compress(json.dumps(payload, separators=(',', ':')).encode(), mtime=0))
    print(json.dumps({k: v for k, v in payload.items() if k != 'rows'}))


if __name__ == '__main__':
    main()
