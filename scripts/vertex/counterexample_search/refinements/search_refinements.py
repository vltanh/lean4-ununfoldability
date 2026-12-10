"""Exact convex refinements of the seven-face concave obstruction.

Discovery only. A returned support chain is a verified positive certificate;
failure/time limit would not establish vertex ununfoldability.
"""
from fractions import Fraction as Q
from itertools import combinations
from collections import Counter
from pathlib import Path
import json
import random
import time


def sub(a, b):
    return tuple(x-y for x,y in zip(a,b))


def dot(a, b):
    return sum(x*y for x,y in zip(a,b))


def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])


def mix(a, b, t):
    return tuple((1-t)*x+t*y for x,y in zip(a,b))


def normal(points):
    for i in range(1,len(points)-1):
        n=cross(sub(points[i],points[0]),sub(points[i+1],points[0]))
        if any(n):
            return n
    raise ValueError('Zero area')


def convex(points):
    n=normal(points)
    if any(dot(n,sub(p,points[0])) for p in points):
        return False
    signs=[]
    for i,a in enumerate(points):
        b=points[(i+1)%len(points)]
        for p in points:
            v=dot(n,cross(sub(b,a),sub(p,a)))
            if v:
                signs.append(v>0)
    return bool(signs) and (all(signs) or not any(signs))


def support_pairs(points, face):
    coords=[points[v] for v in face]
    n=normal(coords)
    result={}
    for i,a in enumerate(coords):
        direction=cross(n,sub(coords[(i+1)%len(coords)],a))
        values=[dot(direction,p) for p in coords]
        lo,hi=min(values),max(values)
        assert lo<hi
        for j in range(len(face)):
            if values[j]!=lo:
                continue
            for k in range(len(face)):
                if values[k]==hi:
                    result[frozenset((face[j],face[k]))]=direction
    return result


def make(lambdas, alphas):
    p={'P':(Q(10),)*3}
    for i in range(3):
        p[f'X{i}']=tuple(Q(0 if j==i else -5) for j in range(3))
        p[f'Y{i}']=tuple(Q(-2 if j==i else 0) for j in range(3))
        p[f'Z{i}']=tuple(Q(-11 if j==i else 0) for j in range(3))
    for i in range(3):
        j,k=(i+1)%3,(i+2)%3
        p[f'W{i}']=mix(p['P'],p[f'X{j}'],lambdas[i])
        p[f'D{i}']=mix(p[f'Z{j}'],p[f'Z{k}'],alphas[i])
    f={}
    for i in range(3):
        j,k=(i+1)%3,(i+2)%3
        f[f'A{i}']=[f'W{i}',f'X{j}',f'Y{i}']
        f[f'C{i}']=['P',f'W{i}',f'Y{i}',f'X{k}',f'W{j}']
        f[f'L{i}']=[f'Z{j}',f'D{i}',f'X{i}',f'Y{j}']
        f[f'R{i}']=[f'D{i}',f'Z{k}',f'Y{k}',f'X{i}']
    f['B']=['Z0','D2','Z1','D0','Z2','D1']
    return p,f


def incidence_check(points, faces):
    counts=Counter()
    face_edges={}
    for name,face in faces.items():
        assert len(set(face))==len(face)
        edges={frozenset((v,face[(i+1)%len(face)])) for i,v in enumerate(face)}
        face_edges[name]=edges
        counts.update(edges)
    assert len(points)-len(counts)+len(faces)==2
    assert set(counts.values())=={2}
    for a,b in combinations(faces,2):
        shared=set(faces[a])&set(faces[b])
        assert len(shared)<=1 or (len(shared)==2 and frozenset(shared) in face_edges[a]&face_edges[b])
    return len(counts)


def find_chain(faces, supports, seconds=0.2):
    names=list(faces)
    labels=sorted(set().union(*map(set,faces.values())))
    li={v:i for i,v in enumerate(labels)}
    memberships={v:[i for i,f in enumerate(names) if v in faces[f]] for v in labels}
    ports=[]
    for name in names:
        ports.append({v:[w for w in faces[name] if frozenset((v,w)) in supports[name]] for v in faces[name]})
    all_mask=(1<<len(names))-1
    deadline=time.monotonic()+seconds
    nodes=0
    failed=set()

    def dfs(current, used, incoming, hinges, order, join):
        nonlocal nodes
        nodes+=1
        if nodes%2048==0 and time.monotonic()>deadline:
            raise TimeoutError
        if used==all_mask:
            return order,join
        state=(current,used,incoming,hinges)
        if state in failed:
            return None
        out=faces[names[current]] if incoming is None else ports[current][incoming]
        candidates=[]
        for v in out:
            if hinges>>li[v]&1:
                continue
            for nxt in memberships[v]:
                if used>>nxt&1:
                    continue
                degree=sum(not(used>>k&1) and k!=nxt for w in ports[nxt][v] for k in memberships[w])
                candidates.append((degree,nxt,v))
        candidates.sort()
        for _,nxt,v in candidates:
            ans=dfs(nxt,used|(1<<nxt),v,hinges|(1<<li[v]),order+[nxt],join+[v])
            if ans:
                return ans
        failed.add(state)
        return None

    try:
        for start in sorted(range(len(names)),key=lambda i:len(supports[names[i]])):
            ans=dfs(start,1<<start,None,0,[start],[])
            if ans:
                order,hinges=ans
                order=[names[i] for i in order]
                assert len(set(order))==len(names)
                assert len(set(hinges))==len(hinges)==len(names)-1
                for j,v in enumerate(hinges):
                    assert v in faces[order[j]] and v in faces[order[j+1]]
                for j in range(1,len(names)-1):
                    assert frozenset((hinges[j-1],hinges[j])) in supports[order[j]]
                return {'status':'verified_support_chain','order':order,'hinges':hinges,'nodes':nodes}
    except TimeoutError:
        return {'status':'timeout','nodes':nodes}
    return {'status':'no_distinct_hinge_chain','nodes':nodes}


def main():
    rng=random.Random(20261210)
    results=[]
    shape_counts=Counter()
    cases=[((Q(a,10),)*3,(Q(b,10),)*3) for a in range(1,10) for b in range(1,10)]
    # Exact convexity gives 0 < lambda_i <= 2/3 and
    # 43/88 <= alpha_i <= 45/88 for this subdivision.
    cases += [(tuple(Q(rng.randrange(1,201),300) for _ in range(3)),tuple(Q(43,88)+Q(rng.randrange(101),4400) for _ in range(3))) for _ in range(1200)]
    seen=set()
    for ls,aa in cases:
        p,f=make(ls,aa)
        if not all(convex([p[v] for v in face]) for face in f.values()):
            continue
        e=incidence_check(p,f)
        supports={name:support_pairs(p,face) for name,face in f.items()}
        fingerprint=tuple(tuple(sorted(tuple(sorted(pair)) for pair in supports[name])) for name in f)
        duplicate=fingerprint in seen
        seen.add(fingerprint)
        shape_counts[tuple(len(face) for face in f.values())]+=1
        ans=find_chain(f,supports)
        entry={'lambda':list(map(str,ls)),'alpha':list(map(str,aa)),'counts':[len(p),e,len(f)],'support_profile_duplicate':duplicate,**ans}
        results.append(entry)
        if ans['status']!='verified_support_chain':
            print(json.dumps(entry),flush=True)
        if len(results)%50==0:
            print('progress',len(results),'valid',len(seen),'profiles',dict(Counter(r['status'] for r in results)),flush=True)
    out={'attempted':len(cases),'valid':len(results),'distinct_support_profiles':len(seen),'statuses':dict(Counter(r['status'] for r in results)),'results':results}
    Path(__file__).with_name('results.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({k:v for k,v in out.items() if k!='results'}),flush=True)


if __name__=='__main__':
    main()
