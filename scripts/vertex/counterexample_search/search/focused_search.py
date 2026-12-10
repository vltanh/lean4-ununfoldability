"""Focused exact-geometry filters for convex-faced counterexample research.

A successful support trail proves vertex unfoldability; absence of this
particular certificate never proves vertex ununfoldability. Floating MILP
solutions are accepted only after an independent integral graph replay.
"""
from collections import defaultdict, deque
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import json, random, time

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix

HERE = Path(__file__).resolve().parent


def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def scale(k,a): return tuple(k*x for x in a)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def cross(a,b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def pair(a,b): return tuple(sorted((a,b)))


def zonohedron(generators):
    """All facets are obtained directly from generator-pair normals."""
    assert all(dot(cross(a,b),c) != 0 for a,b,c in combinations(generators,3))
    pts, index, faces = [], {}, []
    for i,j in combinations(range(len(generators)),2):
        a,b = generators[i],generators[j]
        normal = cross(a,b)
        base = (0,0,0)
        for k,g in enumerate(generators):
            if k not in (i,j):
                base = add(base, scale(1 if dot(normal,g)>0 else -1,g))
        for s in (1,-1):
            c = scale(s,base)
            cycle = [add(c,add(a,b)), add(c,sub(b,a)), sub(c,add(a,b)), add(c,sub(a,b))]
            if s == -1: cycle.reverse()
            f=[]
            for p in cycle:
                if p not in index: index[p]=len(pts);pts.append(p)
                f.append(index[p])
            faces.append(f)
    return pts,faces


def transform(points,c,k):
    denominators = [k+dot(c,p) for p in points]
    assert min(denominators)>0
    return [tuple(Q(x,d) for x in p) for p,d in zip(points,denominators)]


def exact_quad_supports(points,faces):
    supports=[]
    for f in faces:
        assert len(f)==4
        pp=[points[v] for v in f]
        n=cross(sub(pp[1],pp[0]),sub(pp[2],pp[0]))
        assert n!=(0,0,0) and dot(n,sub(pp[3],pp[0]))==0
        assert all(dot(n,cross(sub(pp[(i+1)%4],pp[i]),sub(pp[(i+2)%4],pp[(i+1)%4])))>0 for i in range(4))
        chosen={pair(f[0],f[2]),pair(f[1],f[3])}
        for i in range(4):
            a,b,c,d=(pp[(i+t)%4] for t in range(4))
            # Equivalent to the sum of the two endpoint angles being <= pi.
            if dot(n,cross(sub(d,a),sub(c,b)))>=0:
                chosen.add(pair(f[i],f[(i+1)%4]))
        supports.append(sorted(chosen))
    return supports


def exact_support_graphs(points, faces, with_directions=False):
    """Full positive weak support graphs of arbitrary convex planar faces.

    Input coordinates should be integers or fractions (not approximate
    floats). Each pair is accompanied, optionally, by an exact direction
    exhibiting it. Edge-normal directions suffice: any weakly antipodal
    pair persists to an endpoint of its closed interval of directions,
    where at least one support line contains a polygon edge.
    """
    coordinates=[tuple(Q(x) for x in p) for p in points]
    graphs=[];certificates=[]
    for f in faces:
        pp=[coordinates[v] for v in f]
        n=next((cross(sub(b,a),sub(c,a)) for a,b,c in combinations(pp,3)
                if cross(sub(b,a),sub(c,a))!=(0,0,0)),None)
        assert n is not None, "Zero-area face"
        assert all(dot(n,sub(p,pp[0]))==0 for p in pp), "Nonplanar face"
        side_values=[dot(n,cross(sub(b,a),sub(p,a)))
                     for a,b in zip(pp,pp[1:]+pp[:1]) for p in pp]
        assert all(x>=0 for x in side_values) or all(x<=0 for x in side_values), "Nonconvex face"
        witnesses={}
        for a,b in zip(pp,pp[1:]+pp[:1]):
            d=cross(n,sub(b,a))
            if d==(0,0,0):continue
            values=[dot(d,p) for p in pp]
            lo,hi=min(values),max(values)
            assert lo<hi
            minima=[f[i] for i,x in enumerate(values) if x==lo]
            maxima=[f[i] for i,x in enumerate(values) if x==hi]
            for u,v in product(minima,maxima):
                witnesses.setdefault(pair(u,v),d if u<v else scale(-1,d))
        graphs.append(sorted(witnesses));certificates.append(witnesses)
    return (graphs,certificates) if with_directions else graphs


def bipartite_stats(n,faces):
    adj=[set() for _ in range(n)]
    for f in faces:
        for a,b in zip(f,f[1:]+f[:1]):adj[a].add(b);adj[b].add(a)
    color={0:0};todo=[0]
    while todo:
        a=todo.pop()
        for b in adj[a]:
            if b in color: assert color[b]!=color[a]
            else: color[b]=1-color[a];todo.append(b)
    assert len(color)==n
    return {"vertices":n,"edges":sum(map(len,adj))//2,"faces":len(faces),
            "odd_by_bipartition":[sum(len(adj[v])%2==1 and color[v]==s for v in range(n)) for s in (0,1)],
            "degrees":dict((d,sum(len(x)==d for x in adj)) for d in sorted(set(map(len,adj))))}


def euler_transversal(n,faces,supports,seconds=3):
    """One chosen edge per face, Euler parity, and face-incidence flow."""
    nf=len(faces)
    options=[(f,a,b) for f,pp in enumerate(supports) for a,b in pp]
    ns=len(options)
    incidence=[(f,v) for f,cycle in enumerate(faces) for v in cycle]
    ni=len(incidence)
    # x options; k half-degrees; y odd indicators; two directed flows per incidence.
    nv=ns+2*n+2*ni
    integrality=np.zeros(nv)
    integrality[:ns+2*n]=1
    upper=np.full(nv,nf-1,dtype=float);upper[:ns]=1
    upper[ns:ns+n]=nf;upper[ns+n:ns+2*n]=1
    rr=[];cc=[];vv=[];lo=[];hi=[]
    def constraint(terms,l,u):
        row=len(lo);lo.append(l);hi.append(u)
        for j,x in terms.items():rr.append(row);cc.append(j);vv.append(x)
    choice_f=defaultdict(list);choice_v=defaultdict(list);choice_fv=defaultdict(list)
    for j,(f,a,b) in enumerate(options):
        choice_f[f].append(j)
        for v in (a,b):choice_v[v].append(j);choice_fv[f,v].append(j)
    for f in range(nf):constraint({j:1 for j in choice_f[f]},1,1)
    for v in range(n):
        t={j:1 for j in choice_v[v]};t[ns+v]=-2;t[ns+n+v]=-1
        constraint(t,0,0)
    constraint({ns+n+v:1 for v in range(n)},0,2)
    flows=[{} for _ in range(nf+n)]
    for j,(f,v) in enumerate(incidence):
        forward=ns+2*n+2*j;backward=forward+1
        flows[f][forward]=1;flows[f][backward]=-1
        flows[nf+v][forward]=-1;flows[nf+v][backward]=1
        for flow in (forward,backward):
            t={k:-(nf-1) for k in choice_fv[f,v]};t[flow]=1
            constraint(t,-np.inf,0)
    for j,t in enumerate(flows):
        value=nf-1 if j==0 else (-1 if j<nf else 0)
        constraint(t,value,value)
    matrix=coo_matrix((vv,(rr,cc)),shape=(len(lo),nv)).tocsc()
    start=time.monotonic()
    result=milp(np.zeros(nv),integrality=integrality,bounds=Bounds(np.zeros(nv),upper),
                constraints=LinearConstraint(matrix,np.array(lo),np.array(hi)),
                options={"time_limit":seconds,"mip_rel_gap":0})
    elapsed=time.monotonic()-start
    if result.x is None:
        return {"status":"solver_infeasible" if result.status==2 else "unresolved",
                "seconds":round(elapsed,3),"message":result.message}
    selected=[options[j] for j in range(ns) if result.x[j]>0.5]
    assert len(selected)==nf and sorted(f for f,a,b in selected)==list(range(nf))
    adj=defaultdict(list)
    for f,a,b in selected:
        assert pair(a,b) in supports[f]
        adj[a].append((f,b));adj[b].append((f,a))
    odd=[v for v,xx in adj.items() if len(xx)%2]
    assert len(odd) in (0,2)
    reached={next(iter(adj))};pending=list(reached)
    while pending:
        v=pending.pop()
        for _,w in adj[v]:
            if w not in reached:reached.add(w);pending.append(w)
    assert reached==set(adj)
    # Exact Hierholzer replay yields a trail covering the selected face edges.
    start=odd[0] if odd else min(adj)
    unused={f for f,a,b in selected};stack=[(start,None)];reverse=[]
    while stack:
        v,via=stack[-1]
        nxt=next(((f,w) for f,w in adj[v] if f in unused),None)
        if nxt is None:
            reverse.append(stack.pop())
        else:
            f,w=nxt;unused.remove(f);stack.append((w,f))
    path=list(reversed(reverse))
    trail=[[path[j+1][1],path[j][0],path[j+1][0]] for j in range(len(path)-1)]
    assert len(trail)==nf and sorted(x[0] for x in trail)==list(range(nf))
    return {"status":"positive_exact_witness","seconds":round(elapsed,3),
            "selected":selected,"trail":trail}


def general_generators(count,rng):
    out=[]
    while len(out)<count:
        v=tuple(rng.randint(-11,11) for _ in range(3))
        if v==(0,0,0):continue
        if any(cross(u,v)==(0,0,0) for u in out):continue
        if any(dot(cross(a,b),v)==0 for a,b in combinations(out,2)):continue
        out.append(v)
    return out


def main():
    rng=random.Random(20261210)
    report=[]
    for ng in (6,7,8):
        for shape in range(3):
            gens=general_generators(ng,rng)
            points,faces=zonohedron(gens)
            stats=bipartite_stats(len(points),faces)
            for deformation in range(4):
                c=tuple(rng.randint(-9,9) for _ in range(3))
                if c==(0,0,0):c=(1,2,3)
                # Vary proximity of the projective plane at infinity.
                gap=(1,3,15,100)[deformation]
                k=max(abs(dot(c,p)) for p in points)+gap
                transformed=transform(points,c,k)
                supports=exact_quad_supports(transformed,faces)
                witness=euler_transversal(len(points),faces,supports,seconds=4)
                rec={"kind":"projective_zonohedron","generators":gens,"c":c,"k":k,
                     "faces":faces,"source_vertices":points,"stats":stats,
                     "support_sizes":{str(z):sum(len(x)==z for x in supports) for z in sorted(set(map(len,supports)))},
                     "supports":supports,**witness}
                report.append(rec)
                (HERE/'projective_zonohedra_results.json').write_text(json.dumps(report,indent=2)+'\n')
                print(ng,shape,deformation,stats['odd_by_bipartition'],rec['support_sizes'],witness['status'],witness['seconds'],flush=True)
                if witness['status']=='solver_infeasible':
                    print('Candidate requires exact infeasibility audit.',flush=True)
                    return
    print('Completed',len(report),'exact-geometry cases.',flush=True)


if __name__=='__main__':main()
