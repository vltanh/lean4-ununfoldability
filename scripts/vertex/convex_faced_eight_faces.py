"""Check a finite original-face strip certificate using only the standard library.

The checker verifies:
  * fourteen pairwise nonisomorphic eight-vertex spherical triangulations;
  * their dual face cycles;
  * every listed path and its seven distinct original vertex hinges;
  * exhaustive enumeration of the permitted cyclic support models;
  * coverage of every assignment of one model to each original face.

It does not prove convex support-model completeness, the fourteen-type
classification, or the geometric dual-completion bridge. Those are the
separate pen-and-paper premises. The checker imports no discovery code.
"""
from itertools import combinations,permutations,product
from functools import lru_cache
from pathlib import Path
from collections import Counter
import json,sys


@lru_cache(None)
def support_patterns(n):
    """All spanning n-edge graphs whose disjoint edges cross cyclically."""
    result=[]
    for edges in combinations(tuple(combinations(range(n),2)),n):
        if {v for edge in edges for v in edge}!=set(range(n)):
            continue
        okay=True
        for (a,b),(c,d) in combinations(edges,2):
            if len({a,b,c,d})==4 and not (a<c<b<d or c<a<d<b):
                okay=False
                break
        if okay:
            result.append(frozenset(edges))
    return tuple(result)


def canonical_graph(edges,n):
    """Exact isomorphism invariant by degree-preserving relabeling."""
    degrees=[sum(v in edge for edge in edges) for v in range(n)]
    levels=sorted(set(degrees))
    blocks=[[v for v in range(n) if degrees[v]==d] for d in levels]
    pair_indices={pair:i for i,pair in enumerate(combinations(range(n),2))}
    best=None
    for parts in product(*(permutations(block) for block in blocks)):
        order=tuple(v for part in parts for v in part)
        positions={v:i for i,v in enumerate(order)}
        code=sum(1<<pair_indices[tuple(sorted((positions[a],positions[b])))] for a,b in edges)
        if best is None or code<best:
            best=code
    return tuple(sorted(degrees)),best


def check_map(record):
    triangles=record['dual_triangles']
    faces=record['faces']
    assert len(triangles)==12 and len(faces)==8
    assert all(len(t)==3 and len(set(t))==3 and set(t)<=set(range(8)) for t in triangles)
    assert len({tuple(sorted(t)) for t in triangles})==12
    edge_counts=Counter(tuple(sorted(e)) for t in triangles for e in combinations(t,2))
    assert len(edge_counts)==18 and set(edge_counts.values())=={2}
    edges=set(edge_counts)
    reached={0}
    while True:
        enlarged=reached|{b for a,b in edges if a in reached}|{a for a,b in edges if b in reached}
        if enlarged==reached:
            break
        reached=enlarged
    assert reached==set(range(8))
    for v,face in enumerate(faces):
        assert len(face)==len(set(face))>=3
        assert set(face)=={i for i,t in enumerate(triangles) if v in t}
        for a,b in zip(face,face[1:]+face[:1]):
            assert len(set(triangles[a])&set(triangles[b]))==2
    # The verified links are cycles and every edge is in two triangles:
    # this is a closed connected two-manifold. Euler characteristic 2
    # certifies a sphere. The given face cycles are exactly its dual.
    assert 8-len(edges)+len(triangles)==2
    dual_edges=Counter(tuple(sorted((a,b))) for f in faces for a,b in zip(f,f[1:]+f[:1]))
    assert len(dual_edges)==18 and set(dual_edges.values())=={2}
    assert all(sum(v in edge for edge in dual_edges)==3 for v in range(12))
    return canonical_graph(edges,8)


def check_paths(record):
    faces=record['faces']
    patterns=[support_patterns(len(face)) for face in faces]
    domains=[len(p) for p in patterns]
    assert record['model_counts']==domains
    count=1
    for d in domains:
        count*=d
    assert count==record['assignment_count']
    boxes=[]
    for path in record['paths']:
        order,hinges=path['order'],path['hinges']
        assert sorted(order)==list(range(8))
        assert len(hinges)==len(set(hinges))==7
        for j,v in enumerate(hinges):
            assert v in faces[order[j]] and v in faces[order[j+1]]
        box=[set(range(d)) for d in domains]
        for j,fi in enumerate(order[1:-1],1):
            a=faces[fi].index(hinges[j-1])
            b=faces[fi].index(hinges[j])
            pair=tuple(sorted((a,b)))
            box[fi]={i for i,pattern in enumerate(patterns[fi]) if pair in pattern}
            assert box[fi]
        boxes.append(box)
    return domains,boxes


def check_coverage(domains,boxes):
    """Partition by model choices; merge only identical exact residual states."""
    masks=[]
    for fi,domain in enumerate(domains):
        masks.append([sum(1<<j for j,box in enumerate(boxes) if choice in box[fi])
                      for choice in range(domain)])
    free=[0]*(len(domains)+1)
    free[-1]=(1<<len(boxes))-1
    for fi in reversed(range(len(domains))):
        free[fi]=free[fi+1]&sum(1<<j for j,box in enumerate(boxes) if len(box[fi])==domains[fi])
    calls=0

    @lru_cache(None)
    def recurse(fi,active):
        nonlocal calls
        calls+=1
        if not active:
            return ()
        if active&free[fi]:
            return None
        assert fi<len(domains)
        seen=set()
        for choice,mask in enumerate(masks[fi]):
            child=active&mask
            if child in seen:
                continue
            seen.add(child)
            failure=recurse(fi+1,child)
            if failure is not None:
                return (choice,)+failure
        return None

    failure=recurse(0,(1<<len(boxes))-1)
    assert failure is None,('Uncovered model prefix',failure)
    return calls


def main(path):
    certificate=json.loads(path.read_text())
    assert certificate['format']=='convex-eight-face-support-paths-v1'
    assert [len(support_patterns(n)) for n in range(3,8)]==[1,4,11,26,57]
    records=certificate['graphs']
    assert len(records)==14
    assert len({r['id'] for r in records})==14
    canonical=set();assignments=0;paths=0
    for record in records:
        form=check_map(record)
        assert form not in canonical,('Isomorphic duplicate',record['id'])
        canonical.add(form)
        domains,boxes=check_paths(record)
        calls=check_coverage(domains,boxes)
        assignments+=record['assignment_count']
        paths+=len(boxes)
        print(f"{record['id']}: {record['assignment_count']:,} assignments; "
              f"{len(boxes)} paths; {calls} exact partition states")
    assert certificate['counts']=={'graphs':14,'assignments':assignments,'paths':paths}
    print(f"PASS: 14 distinct maps, {assignments:,} assignments, {paths} paths; "
          "every path has seven distinct hinges.")


if __name__=='__main__':
    main(Path(sys.argv[1]) if len(sys.argv)>1 else
         Path(__file__).resolve().parents[2] / 'data/vertex/convex_faced_eight_face_certificate.json')
