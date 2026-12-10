"""Verify weak-hull refinement and every remaining geometric completion table.

The coplanarity, notch, and height arguments are mathematical premises proved
in the notes. This program verifies the exhaustive finite refinements, the
simple exclusions readable from incidence data, and every alternative in
each proved weak-pair disjunction. Only the Python standard library is used.
"""
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
from pathlib import Path
import json
from minima_verify_support_certificate import read_json, verify_trail

ROOT=Path(__file__).resolve().parents[3]/"data"/"vertex"/"minima"


@lru_cache(None)
def cyclic_support_graphs(n):
    edges=list(combinations(range(n),2));result=[]
    for graph in combinations(edges,n):
        if set().union(*(set(e) for e in graph))!=set(range(n)):continue
        if all(set(e)&set(f) or ((e[0]<f[0]<e[1]<f[1]) or
                                (f[0]<e[0]<f[1]<e[1]))
               for e,f in combinations(graph,2)):
            result.append(graph)
    return tuple(result)


def expected_refinement(cycle,original):
    if original['kind']!='four_ports':
        return [(frozenset(tuple(p) for p in original['pairs']),
                 frozenset(original['excluded']),tuple(original['hull']))]
    ports=set(original['hull']);required={tuple(p) for p in original['pairs']}
    result=[]
    for count in range(4,len(cycle)+1):
        for hull in combinations(cycle,count):
            if not ports<=set(hull):continue
            for graph in cyclic_support_graphs(count):
                pairs=frozenset(tuple(sorted((hull[a],hull[b]))) for a,b in graph)
                if required<=pairs:
                    result.append((pairs,frozenset(cycle)-set(hull),hull))
    return result


def normalize(model):
    return (frozenset(tuple(p) for p in model['pairs']),
            frozenset(model['excluded']),tuple(model['hull']))


def pair_check(trail,selected):
    pairs=verify_trail(trail,len(selected))
    assert all(pairs[f] in selected[f][0] for f in range(len(selected)))


def adjacent_reflex_collision(faces,selected):
    forced={}
    for f,(cycle,(_,excluded,hull)) in enumerate(zip(faces,selected)):
        for i,v in enumerate(cycle):
            if v in excluded and cycle[i-1] in hull and cycle[(i+1)%len(cycle)] in hull:
                forced.setdefault(v,[]).append(f)
    for v,incident in forced.items():
        for a,b in combinations(incident,2):
            if len(set(faces[a])&set(faces[b]))==2:
                return (v,a,b)
    return None


NOTCH_CASES={
    'V9E14_004':((4,5,6),frozenset((0,7,8)),frozenset((3,4,6))),
    'V9E15_010':((5,6,7),frozenset((0,7,8)),frozenset((3,4,6))),
    'V9E15_011':((5,6,7),frozenset((2,3,4)),frozenset((1,5,8))),
}


def verify_notch_input(graph,selected):
    face_ids,inner,outer=NOTCH_CASES[graph['id']]
    assert any(set(c)==inner for c in graph['faces'])
    degrees=[0]*graph['V']
    for a,b in graph['edges']:degrees[a]+=1;degrees[b]+=1
    assert all(degrees[v]==3 for v in inner)
    assert set().union(*(set(graph['faces'][f]) for f in face_ids))==set(range(graph['V']))
    appearances=Counter()
    for f in face_ids:
        cycle=graph['faces'][f];_,omitted,hull=selected[f]
        assert len(cycle)==5 and len(hull)==3 and len(omitted)==2
        assert omitted<=inner
        appearances.update(omitted)
        positions=[cycle.index(v) for v in omitted]
        assert (positions[0]-positions[1])%5 in (1,4)
        ends={cycle[(i+d)%5] for i in positions for d in (-1,1)}-set(omitted)
        assert len(ends)==2 and ends<=outer
    assert all(appearances[v]==2 for v in inner)


WEAK_DISJUNCTIONS={
    ('V9E14_002',0):[(4,1,5)],
    ('V9E14_003',1):[(6,1,7)],
    ('V9E14_003',3):[(6,5,7)],
    ('V9E14_003',4):[(6,5,7)],
    ('V9E14_006',0):[(4,5,7)],
    ('V9E14_006',1):[(4,5,7)],
    ('V9E14_006',2):[(4,5,7)],
    ('V9E15_009',0):[(5,0,2),(5,2,8),(6,0,4),(6,4,6),(7,1,7),(7,5,7)],
    ('V9E15_033',0):[(5,3,4),(7,1,7),(7,5,7)],
    ('V9E15_057',0):[(4,5,7),(7,0,2),(7,2,8)],
    ('V9E15_068',0):[(3,5,7),(4,2,8)],
}


def main():
    graphs={r['id']:r for r in read_json(ROOT/'minima_graph_catalogue.json')['graphs']}
    residuals={r['id']:r for r in read_json(ROOT/'minima_support_residuals.json')}
    refined=read_json(ROOT/'minima_weak_refine_results.json')
    assert {(r['id'],r['failure_index']) for r in refined}=={
        (ident,k) for ident,r in residuals.items() for k in range(len(r['failures']))}
    assert len(refined)==29
    trails={}
    for row in read_json(ROOT/'minima_construction_flat_trails.json'):
        f,a,b=row['extra_pair'];key=(row['id'],row['failure'],f,min(a,b),max(a,b))
        trails[key]=row['trail']
    for row in read_json(ROOT/'minima_lower_e15_flat_trails.json'):
        a,b=row['additional_weak_pair'];key=(row['id'],0,row['face'],min(a,b),max(a,b))
        trails[key]=row['trail']
    counts=Counter()
    for row in refined:
        key=(row['id'],row['failure_index']);graph=graphs[row['id']]
        original=residuals[key[0]]['failures'][key[1]]
        assert row['original_choices']==original['choices']
        expected=[expected_refinement(c,m) for c,m in zip(graph['faces'],original['selected'])]
        assert len(row['options'])==len(expected)
        for got,want in zip(row['options'],expected):assert list(map(normalize,got))==want
        all_choices=set(product(*(range(len(o)) for o in expected)))
        seen=set()
        for w in row['witnesses']:
            c=tuple(w['choices']);assert c in all_choices and c not in seen;seen.add(c)
            pair_check(w['trail'],[o[a] for o,a in zip(expected,c)])
            counts['refined_support_trails']+=1
        for unresolved in row['unresolved']:
            c=tuple(unresolved['choices']);assert c in all_choices and c not in seen;seen.add(c)
            selected=[o[a] for o,a in zip(expected,c)]
            assert list(map(normalize,unresolved['selected']))==selected
            excluded=set().union(*(m[1] for m in selected))
            if len(excluded)>graph['V']-4:
                counts['global_hull_exclusions']+=1;continue
            if adjacent_reflex_collision(graph['faces'],selected):
                counts['shared_edge_exclusions']+=1;continue
            if key[0] in NOTCH_CASES:
                verify_notch_input(graph,selected)
                counts['notch_lemma_exclusions']+=1;continue
            assert key in WEAK_DISJUNCTIONS,('unresolved geometric case',key,c)
            for f,a,b in WEAK_DISJUNCTIONS[key]:
                tkey=(*key,f,min(a,b),max(a,b));assert tkey in trails,tkey
                assert a in graph['faces'][f] and b in graph['faces'][f]
                augmented=list(selected)
                pairs,omitted,hull=augmented[f]
                augmented[f]=(pairs|{tuple(sorted((a,b)))},omitted,hull)
                pair_check(trails[tkey],augmented)
                counts['geometric_weak_pair_trails']+=1
            counts['weak_pair_geometric_cases']+=1
        assert seen==all_choices
        counts['refined_assignments']+=len(all_choices)
    report={'status':'all_residual_finite_completions_verified',
            'conservative_residual_models':29,'open_residual_models':0,
            'counts':dict(counts),
            'geometric_premises':'Proofs in count-minima-lower-tables.md, '
                'count-minima-residuals.md, and count-minima-audit.md; '
                'the checker validates their finite incidence inputs and all completion alternatives.'}
    (ROOT/'minima_residual_verification.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))


if __name__=='__main__':main()
