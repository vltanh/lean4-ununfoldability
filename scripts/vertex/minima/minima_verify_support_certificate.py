"""Independent, standard-library-only verification of finite support tables.

No geometric search, networkx, SAT, numerical tolerances, or external solver is
used. The geometric premises are stated in the accompanying proof notes:
strict support models, the four-global-hull-vertices bound, the cubic reflex
exclusion, and the noncrossing Euler strip lemma. This checker verifies the
finite combinatorial claims and reports, rather than suppresses, residuals.
"""
from itertools import combinations, product
from pathlib import Path
import json
import gzip

ROOT=Path(__file__).resolve().parents[3]/"data"/"vertex"/"minima"


def read_json(path):
    path=Path(path)
    if path.exists():return json.loads(path.read_text())
    with gzip.open(str(path)+'.gz','rt') as source:return json.load(source)


def models_for(cycle):
    if len(cycle)==3:
        return [(frozenset(combinations(sorted(cycle),2)),frozenset(),frozenset(cycle))]
    output=[]
    for positions in combinations(range(len(cycle)),3):
        hull=frozenset(cycle[i] for i in positions)
        output.append((frozenset(combinations(sorted(hull),2)),frozenset(cycle)-hull,hull))
    for a,b,c,d in combinations(range(len(cycle)),4):
        pairs=frozenset((tuple(sorted((cycle[a],cycle[c]))),
                         tuple(sorted((cycle[b],cycle[d])))))
        output.append((pairs,frozenset(),frozenset(cycle[i] for i in (a,b,c,d))))
    return output


def excluded_by_geometry(graph,choice):
    if len(set().union(*(m[1] for m in choice)))>graph['V']-4:
        return True
    degree=[0]*graph['V']
    for a,b in graph['edges']:degree[a]+=1;degree[b]+=1
    reflex_count=[0]*graph['V']
    for cycle,(_,omitted,hull) in zip(graph['faces'],choice):
        for i,v in enumerate(cycle):
            if v in omitted and cycle[i-1] in hull and cycle[(i+1)%len(cycle)] in hull:
                reflex_count[v]+=1
    return any(d==3 and r>1 for d,r in zip(degree,reflex_count))


def verify_trail(trail,face_count):
    assert len(trail)==face_count
    assert sorted(row[0] for row in trail)==list(range(face_count))
    assert all(a!=b for _,a,b in trail)
    assert all(a[2]==b[1] for a,b in zip(trail,trail[1:]))
    return {f:tuple(sorted((a,b))) for f,a,b in trail}


def verify_record(graph,record):
    assert graph['id']==record['id'] and graph['faces']==record['faces']
    models=[models_for(c) for c in graph['faces']]
    dimensions=[i for i,m in enumerate(models) if len(m)>1]
    assert dimensions==record['dimensions']
    covered=set()
    for certificate in record['certificates']:
        pairs=verify_trail(certificate['trail'],graph['F'])
        for f,cycle in enumerate(graph['faces']):
            assert set(pairs[f])<=set(cycle)
        allowed=[tuple(j for j,m in enumerate(models[f]) if pairs[f] in m[0])
                 for f in dimensions]
        assert tuple(map(tuple,certificate['box']))==tuple(allowed)
        assert all(allowed)
        covered.update(product(*allowed))
    residuals=[];excluded=0;total=0
    for assignment in product(*(range(len(models[f])) for f in dimensions)):
        total+=1
        if assignment in covered:continue
        choice=[m[0] for m in models]
        for f,a in zip(dimensions,assignment):choice[f]=models[f][a]
        if excluded_by_geometry(graph,choice):excluded+=1;continue
        residuals.append(assignment)
    declared=[tuple(b['choices']) for b in record['failures']]
    assert residuals==declared,(graph['id'],residuals,declared)
    for assignment,bad in zip(residuals,record['failures']):
        choice=[m[0] for m in models]
        for f,a in zip(dimensions,assignment):choice[f]=models[f][a]
        for expected,actual in zip(choice,bad['selected']):
            assert expected[0]==frozenset(tuple(p) for p in actual['pairs'])
            assert expected[1]==frozenset(actual['excluded'])
            assert expected[2]==frozenset(actual['hull'])
    return total,len(record['certificates']),excluded,residuals


def main():
    catalogue=read_json(ROOT/'minima_graph_catalogue.json')['graphs']
    graphs={r['id']:r for r in catalogue}
    records=[]
    for name in ('initial','e14','remaining'):
        records.extend(read_json(ROOT/f'minima_support_{name}_results.json'))
    assert len(records)==len(graphs)==len({r['id'] for r in records})
    assert set(graphs)=={r['id'] for r in records}
    totals=[0,0,0];residuals=[]
    for index,r in enumerate(records):
        n,certs,excluded,remaining=verify_record(graphs[r['id']],r)
        for i,value in enumerate((n,certs,excluded)):totals[i]+=value
        if remaining:
            residuals.append({'id':r['id'],'faces':r['faces'],
                              'dimensions':r['dimensions'],'failures':r['failures']})
        if (index+1)%100==0:print('Verified',index+1,'of',len(records),flush=True)
    report={'status':'finite_support_tables_verified_with_explicit_residuals',
            'graph_count':len(records),'model_assignments':totals[0],
            'scaffolds':totals[1],'geometry_exclusions_after_coverage':totals[2],
            'residual_graphs':len(residuals),
            'residual_models':sum(len(r['failures']) for r in residuals)}
    (ROOT/'minima_support_verification.json').write_text(json.dumps(report,indent=2)+'\n')
    (ROOT/'minima_support_residuals.json').write_text(json.dumps(residuals,indent=2)+'\n')
    print(json.dumps(report,indent=2),flush=True)


if __name__=='__main__':main()
