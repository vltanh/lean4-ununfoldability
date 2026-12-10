"""Abstract single-narrow-arc matching relaxation on nonsimple highgon maps.

No metric realization or geometric obstruction is inferred from this code.
Each face's wide arc is one boundary edge; its complementary arc is narrow.
All degree-three source vertices are required to have a wide incidence.
"""
from collections import defaultdict, deque
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import json, random, sys, time
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'global'))
from hinge_conflicts import build_problem, verify_selection


def edges_of(faces):
    return {tuple(sorted((a,b))) for f in faces for a,b in zip(f,f[1:]+f[:1])}


def adjacency(n,edges):
    adj=[set() for _ in range(n)]
    for a,b in edges:adj[a].add(b);adj[b].add(a)
    return adj


def valid_map(faces):
    n=max(v for f in faces for v in f)+1
    if any(len(f)<3 or len(set(f))!=len(f) for f in faces):return False
    ef=defaultdict(list)
    for fi,f in enumerate(faces):
        for a,b in zip(f,f[1:]+f[:1]):ef[tuple(sorted((a,b)))].append(fi)
    if any(len(ff)!=2 for ff in ef.values()):return False
    if n-len(ef)+len(faces)!=2:return False
    for f,g in combinations(faces,2):
        common=set(f)&set(g)
        if len(common)>2:return False
        if len(common)==2:
            a,b=sorted(common)
            if (a,b) not in edges_of([f]) or (a,b) not in edges_of([g]):return False
    adj=adjacency(n,ef)
    if min(map(len,adj))<3:return False
    # Exact small deletion check for three-connectivity.
    for removed in combinations(range(n),2):
        active=set(range(n))-set(removed);seen={next(iter(active))};todo=list(seen)
        while todo:
            v=todo.pop()
            for w in adj[v]&active-seen:seen.add(w);todo.append(w)
        if seen!=active:return False
    return True


def icosahedron():
    up=list(range(1,6));lo=list(range(6,11));faces=[]
    for i in range(5):
        j=(i+1)%5;k=(i-1)%5
        faces += [[0,up[i],up[j]],[11,lo[i],lo[j]],
                  [up[i],up[j],lo[i]],[up[i],lo[k],lo[i]]]
    return faces


def truncate_map(faces):
    ee=edges_of(faces);n=max(v for f in faces for v in f)+1
    directed=sorted((u,v) for a,b in ee for u,v in [(a,b),(b,a)])
    ix={e:i for i,e in enumerate(directed)}
    out=[]
    for v in range(n):
        link=defaultdict(set)
        for f in faces:
            if v not in f:continue
            j=f.index(v);a,b=f[j-1],f[(j+1)%len(f)]
            link[a].add(b);link[b].add(a)
        start=min(link);walk=[start];old=None;at=start
        while True:
            nxt=min(link[at]-({old} if old is not None else set()))
            if nxt==start:break
            walk.append(nxt);old,at=at,nxt
        assert set(walk)==set(link)
        out.append([ix[v,w] for w in walk])
    for f in faces:
        out.append([ix[u,v] for a,b in zip(f,f[1:]+f[:1]) for u,v in [(a,b),(b,a)]])
    assert valid_map(out)
    return out


def contract_matching(faces,count,rng):
    ee=list(edges_of(faces));rng.shuffle(ee)
    chosen=[];used=set()
    for a,b in ee:
        if a not in used and b not in used:
            chosen.append((a,b));used|={a,b}
            if len(chosen)==count:break
    n=max(v for f in faces for v in f)+1
    parent=list(range(n))
    for a,b in chosen:parent[b]=a
    unique=sorted(set(parent));rename={v:i for i,v in enumerate(unique)}
    image=[rename[x] for x in parent]
    out=[]
    for f in faces:
        g=[]
        for v in f:
            w=image[v]
            if not g or g[-1]!=w:g.append(w)
        if g[0]==g[-1]:g.pop()
        out.append(g)
    return out,chosen


def choose_arcs(faces,rng,seconds=3,mode='cycles'):
    """Favor all-narrow induced cycles while honoring every cubic vertex."""
    n=max(v for f in faces for v in f)+1;ee=sorted(edges_of(faces))
    adj=adjacency(n,ee);options=[(fi,a,b) for fi,f in enumerate(faces) for a,b in zip(f,f[1:]+f[:1])]
    nx=len(options);nw=n;ny=len(ee);nv=nx+nw+ny
    rr=[];cc=[];vv=[];lo=[];hi=[]
    def row(t,l,u):
        j=len(lo);lo.append(l);hi.append(u)
        for c,x in t.items():rr.append(j);cc.append(c);vv.append(x)
    byf=defaultdict(list);byv=defaultdict(list)
    for j,(f,a,b) in enumerate(options):
        byf[f].append(j)
        for v in (a,b):
            byv[v].append(j);row({j:1,nx+v:-1},-np.inf,0)
    for f in range(len(faces)):row({j:1 for j in byf[f]},1,1)
    for v in range(n):
        t={j:-1 for j in byv[v]};t[nx+v]=1;row(t,-np.inf,0)
        if len(adj[v])==3:row({nx+v:1},1,1)
    for j,(a,b) in enumerate(ee):
        y=nx+nw+j
        row({y:1,nx+a:1},-np.inf,1)
        row({y:1,nx+b:1},-np.inf,1)
        row({y:1,nx+a:1,nx+b:1},1,np.inf)
    objective=np.zeros(nv)
    eps=1/(n+1)
    objective[nx:nx+nw]=-(1-eps)
    objective[nx+nw:]=-1
    if mode=='vertices':
        objective[nx:nx+nw]=1
        objective[nx+nw:]=-eps
    objective[:nx]=[rng.random()*1e-5 for _ in range(nx)]
    matrix=coo_matrix((vv,(rr,cc)),shape=(len(lo),nv)).tocsc()
    result=milp(objective,integrality=np.ones(nv),bounds=Bounds(0,1),
                constraints=LinearConstraint(matrix,np.array(lo),np.array(hi)),
                options={'time_limit':seconds,'mip_rel_gap':0})
    if result.x is None:return None
    wide=[None]*len(faces)
    for j,(f,a,b) in enumerate(options):
        if result.x[j]>.5:
            assert wide[f] is None;wide[f]=[a,b]
    assert all(x is not None for x in wide)
    assert all(any(v in w for w in wide) for v in range(n) if len(adj[v])==3)
    return wide


def matching_connection(faces,wide):
    base=build_problem(faces)
    narrow=[set(f)-set(w) for f,w in zip(faces,wide)]
    dangerous=[h.vertex in narrow[h.a] and h.vertex in narrow[h.b] for h in base.hinges]
    parent=list(range(len(faces)))
    def root(x):
        while parent[x]!=x:parent[x]=parent[parent[x]];x=parent[x]
        return x
    forest=[]
    for j,h in enumerate(base.hinges):
        if dangerous[j]:continue
        a,b=root(h.a),root(h.b)
        if a!=b:parent[b]=a;forest.append(j)
    roots=sorted({root(f) for f in range(len(faces))});ren={r:i for i,r in enumerate(roots)}
    component=[ren[root(f)] for f in range(len(faces))];nr=len(roots)
    candidates=[];seen=set()
    for j,h in enumerate(base.hinges):
        a,b=component[h.a],component[h.b]
        if not dangerous[j] or a==b:continue
        key=(h.a,h.b)
        if key in seen:continue
        seen.add(key);candidates.append((a,b,(1<<h.a)|(1<<h.b),j))
    full=(1<<nr)-1;states=0
    @lru_cache(None)
    def visit(reached,used):
        nonlocal states
        states+=1
        if reached==full:return ()
        for a,b,resources,j in candidates:
            if used&resources:continue
            aa,bb=bool(reached&(1<<a)),bool(reached&(1<<b))
            if aa==bb:continue
            following=reached|(1<<a)|(1<<b)
            result=visit(following,used|resources)
            if result is not None:return (j,)+result
        return None
    chosen=visit(1,0)
    record={'safe_components':nr,'component_of_face':component,'search_states':states,
            'wide_edges':wide,'faces':faces,'dangerous_hinges':sum(dangerous)}
    if chosen is None:
        record['status']='exact_matching_relaxation_infeasible'
        return record
    # Build exactly the conflict family requested, then replay via global utility.
    atface=defaultdict(list)
    for j,h in enumerate(base.hinges):
        if dangerous[j]:atface[h.a].append(j);atface[h.b].append(j)
    conflicts={tuple(sorted(p)) for xx in atface.values() for p in combinations(xx,2)}
    problem=build_problem(faces,sorted(conflicts))
    selected=forest+list(chosen)
    assert verify_selection(problem,selected,require_tree=True)['valid']
    record.update(status='exact_conflict_free_tree',tree_hinges=[base.hinges[j].triple() for j in selected],
                  selected_dangerous_hinges=[base.hinges[j].triple() for j in chosen])
    return record


def main():
    rng=random.Random(20261211)
    source=truncate_map(icosahedron())
    results=[]
    attempts=0
    while len(results)<24 and attempts<100:
        attempts+=1
        faces,contracted=contract_matching(source,(18,24,28)[len(results)%3],rng)
        if not valid_map(faces):continue
        wide=choose_arcs(faces,rng,seconds=4)
        if wide is None:continue
        r=matching_connection(faces,wide);r['contracted_source_edges']=contracted
        r['source']='truncated_icosahedron';results.append(r)
        (HERE/'narrow_matching_results.json').write_text(json.dumps(results,indent=2)+'\n')
        print(len(results),'V',max(v for f in faces for v in f)+1,'sizes',sorted(map(len,faces)),
              'components',r['safe_components'],'states',r['search_states'],r['status'],flush=True)
        if r['status']=='exact_matching_relaxation_infeasible':break
    print('Finished',len(results),'cases from',attempts,'contractions.',flush=True)


if __name__=='__main__':main()
