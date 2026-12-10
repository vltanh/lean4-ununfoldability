"""Exact integer/dyadic replay of the Lubiw--Lucier nine-face construction.

This checker uses Python's exact integers and Fraction, and integer square roots.
It independently enumerates every dual spanning tree. No floating point, Lean,
or compiled code is used. All input face regions are convex polygons.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt
from functools import lru_cache
from pathlib import Path
import json
import argparse
import gzip

if not __debug__:
    raise RuntimeError('Run this exact checker without Python optimization flags.')

BITS = 100
S = 1 << BITS
V = [
    (Q(12), Q(5), Q(-28, 1000)),
    (Q(0), Q(-13), Q(-25, 1000)),
    (Q(-12), Q(5), Q(-28, 1000)),
    (Q(3, 4), Q(-1, 2), Q(0)),
    (Q(-3, 4), Q(-1, 2), Q(0)),
    (Q(0), Q(1), Q(0)),
    (Q(0), Q(0), Q(1, 10)),
    (Q(0), Q(0), Q(1, 1000)),
]
F = [[6, 5, 0], [6, 0, 3], [6, 3, 1], [6, 1, 4],
     [6, 4, 2], [6, 2, 5], [7, 5, 0, 3], [7, 3, 1, 4], [7, 4, 2, 5]]

def ceildiv(n, d):
    return -((-n)//d)

def box(x):
    x = Q(x)
    return (x.numerator*S//x.denominator,
            ceildiv(x.numerator*S, x.denominator))

def add(a, b): return a[0]+b[0], a[1]+b[1]
def neg(a): return -a[1], -a[0]
def sub(a, b): return add(a, neg(b))
def mul(a, b):
    p = [x*y for x in a for y in b]
    return min(p)//S, ceildiv(max(p), S)
def scale(a, q):
    q = Q(q)
    p = [x*q.numerator for x in a]
    return min(p)//q.denominator, ceildiv(max(p), q.denominator)

@lru_cache(None)
def sqrt_box(q):
    assert q > 0
    lo = isqrt((q.numerator*S*S)//q.denominator)
    hi = lo+1
    assert lo*lo*q.denominator <= q.numerator*S*S <= hi*hi*q.denominator
    return lo, hi

def padd(a,b): return tuple(add(x,y)for x,y in zip(a,b))
def psub(a,b): return tuple(sub(x,y)for x,y in zip(a,b))
def pscale(a,q): return tuple(scale(x,q)for x in a)
def pmul(a,q): return tuple(mul(x,q)for x in a)
def perp(a): return neg(a[1]), a[0]
def det(a,b): return sub(mul(a[0],b[1]),mul(a[1],b[0]))
def orient(a,b,c): return det(psub(b,a),psub(c,a))
def sign(a):
    assert a[0]>0 or a[1]<0, a
    return 1 if a[0]>0 else -1

def sqdist(a,b): return sum((x-y)**2 for x,y in zip(V[a],V[b]))

@lru_cache(None)
def coefficients(a,b,c):
    d=sqdist(a,b)
    alpha=(d+sqdist(a,c)-sqdist(b,c))/(2*d)
    q=sqdist(a,c)/d-alpha**2
    assert q>0
    return alpha, sqrt_box(q)

def develop_point(A,B,a,b,c,side):
    alpha,beta=coefficients(a,b,c)
    d=psub(B,A)
    return padd(padd(A,pscale(d,alpha)),pscale(pmul(perp(d),beta),side))

def make_edges():
    by_edge={}
    for i,f in enumerate(F):
        for a,b in zip(f,f[1:]+f[:1]):
            by_edge.setdefault(tuple(sorted((a,b))),[]).append(i)
    assert all(len(fs)==2 for fs in by_edge.values())
    return [(fs[0],fs[1],edge)for edge,fs in sorted(by_edge.items())]

E=make_edges()

def spanning_trees():
    for t in combinations(range(len(E)),len(F)-1):
        component=list(range(len(F)))
        def root(a):
            while component[a]!=a: a=component[a]
            return a
        for i in t:
            a,b,_=E[i];a,b=root(a),root(b)
            if a==b:break
            component[a]=b
        else:
            assert len({root(a)for a in range(len(F))})==1
            yield t

def develop(t):
    a,b,c=F[0]
    A=(box(0),box(0));B=(sqrt_box(sqdist(a,b)),box(0))
    C=develop_point(A,B,a,b,c,1)
    placed={0:{a:A,b:B,c:C}}
    adj=[[]for _ in F]
    for i in t:
        f,g,e=E[i];adj[f].append((g,e));adj[g].append((f,e))
    queue=[0]
    for f in queue:
        for g,(a,b)in adj[f]:
            if g in placed:continue
            A,B=placed[f][a],placed[f][b]
            c=next(v for v in F[f] if v not in(a,b))
            side=-sign(orient(A,B,placed[f][c]))
            placed[g]={a:A,b:B}
            for c in F[g]:
                if c not in(a,b):
                    placed[g][c]=develop_point(A,B,a,b,c,side)
            queue.append(g)
    assert len(placed)==len(F)
    return [[placed[f][v]for v in F[f]]for f in range(len(F))]

def overlap(p,q):
    witnesses=[];margins=[]
    # Strict overlap of projection intervals on every polygon-edge normal is
    # equivalent to intersecting interiors for full-dimensional convex polygons.
    for r in (p,q):
        for a,b in zip(r,r[1:]+r[:1]):
            d=psub(b,a)
            for u,v in ((p,q),(q,p)):
                value,j,k=max((det(d,psub(x,y))[0],j,k)
                              for j,x in enumerate(u)for k,y in enumerate(v))
                if value<=0:return None
                witnesses.append([j,k]);margins.append(value)
    return min(margins),witnesses

def vecsub(a,b):return tuple(x-y for x,y in zip(a,b))
def cross3(a,b):return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def dot3(a,b):return sum(x*y for x,y in zip(a,b))
def detxy(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

def verify_geometry():
    # The projected polygons are a fan partition of the same simple star-shaped
    # six-gon; each bottom quad is the union of its two projected upper triangles.
    ring=[0,3,1,4,2,5]
    O=(Q(0),Q(0),Q(0))
    radial=[detxy(O,V[a],V[b])for a,b in zip(ring,ring[1:]+ring[:1])]
    assert all(x<0 for x in radial)
    # Verify the boundary is simple by exact orientation separation.
    for i,j in combinations(range(6),2):
        if (i-j)%6 in (1,5):continue
        a,b=V[ring[i]],V[ring[(i+1)%6]]
        c,d=V[ring[j]],V[ring[(j+1)%6]]
        assert detxy(a,b,c)*detxy(a,b,d)>0 or detxy(c,d,a)*detxy(c,d,b)>0
    turns=[];planes=[]
    K=(Q(0),Q(0),(V[6][2]+V[7][2])/2)
    kernel_gaps=[]
    for i,f in enumerate(F):
        p=[V[v]for v in f]
        n=cross3(vecsub(p[1],p[0]),vecsub(p[2],p[0]))
        assert n!=(0,0,0)
        assert all(dot3(n,vecsub(x,p[0]))==0 for x in p)
        z=[detxy(p[k-1],p[k],p[(k+1)%len(p)])for k in range(len(p))]
        assert all(x<0 for x in z)
        # Every vertex lies on the interior side of each polygon edge.
        for k in range(len(p)):
            assert all(detxy(p[k],p[(k+1)%len(p)],x)<=0 for x in p)
        turns.append([str(x)for x in z])
        planes.append([str(x)for x in (*n,-dot3(n,p[0]))])
        gap=dot3(n,vecsub(K,p[0]))
        assert gap>0 if i<6 else gap<0
        kernel_gaps.append(str(abs(gap)))
    # Distinct adjacent original faces are not coplanar. This also checks that
    # the three bottom quadrilaterals are genuine separate maximal planar faces.
    for i,j,e in E:
        p=[V[v]for v in F[i]]
        n=cross3(vecsub(p[1],p[0]),vecsub(p[2],p[0]))
        assert any(dot3(n,vecsub(V[v],p[0]))!=0 for v in F[j])
    assert len(V)-len(E)+len(F)==2
    # Direct three-connectivity check on the original graph.
    for k in range(3):
        for removed in combinations(range(len(V)),k):
            remain=set(range(len(V)))-set(removed)
            seen={min(remain)}
            while True:
                new=seen|{b for _,_,(a,b)in E if a in seen and b in remain}|{a for _,_,(a,b)in E if b in seen and a in remain}
                if new==seen:break
                seen=new
            assert seen==remain
    return {'projected_fan_determinants':[str(x)for x in radial],
            'face_turn_determinants':turns,'face_planes':planes,
            'kernel_point':[str(x)for x in K],'kernel_plane_gaps':kernel_gaps}

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true',help='Regenerate the exact certificate.')
    parser.add_argument('--certificate',type=Path,
                        default=Path(__file__).resolve().parents[2]/'data/edge/convex_faced_nine_certificate.json.gz')
    args=parser.parse_args()
    geometry=verify_geometry()
    records=[];lowest=None
    saved=None
    if not args.write:
        with gzip.open(args.certificate,'rt')as handle:saved=json.load(handle)
        assert saved['vertices']==[[str(x)for x in v]for v in V]
        assert saved['faces']==F and saved['precision_bits']==BITS
    hints={} if saved is None else {tuple(r['tree']):tuple(r['faces'])for r in saved['certificates']}
    if saved is not None:assert len(hints)==len(saved['certificates'])
    for t in spanning_trees():
        polygons=develop(t)
        if saved is not None:
            assert t in hints
            pairs=[hints[t]]
        else:pairs=list(combinations(range(len(F)),2))
        for i,j in pairs:
            assert 0<=i<j<len(F), ('invalid distinct face pair',i,j)
            w=overlap(polygons[i],polygons[j])
            if w is not None:
                margin,witnesses=w
                lowest=margin if lowest is None else min(lowest,margin)
                records.append({'tree':list(t),'faces':[i,j],
                                'positive_numerator':margin,'axis_witnesses':witnesses})
                break
        else:raise AssertionError(('no certified overlap',t))
    assert len(records)==1815
    result={'source':'Lubiw--Lucier 2005/2006; explicit rational specialization',
            'vertices':[[str(x)for x in v]for v in V],'faces':F,'dual_edges':E,
            'precision_bits':BITS,'tree_count':len(records),
            'minimum_projection_gap':str(Q(lowest,S)),
            'minimum_projection_gap_exceeds':'1/10000',
            'geometry':geometry,'certificates':records}
    assert Q(lowest,S)>Q(1,10000)
    if args.write:
        args.certificate.parent.mkdir(parents=True,exist_ok=True)
        # Reproducible compression: no current timestamp in the gzip header.
        payload=(json.dumps(result,separators=(',',':'))+'\n').encode()
        args.certificate.write_bytes(gzip.compress(payload,mtime=0))
    else:
        assert result['certificates']==saved['certificates']
        assert result['geometry']==saved['geometry']
        assert result['minimum_projection_gap']==saved['minimum_projection_gap']
        assert result['tree_count']==saved['tree_count']
        assert json.loads(json.dumps(result['dual_edges']))==saved['dual_edges']
    print(json.dumps({'status':'exact certificate regenerated'if args.write else'exact certificate verified',
                      'vertices':len(V),'edges':len(E),'faces':len(F),
                      'dual_trees':len(records),'precision_bits':BITS,
                      'minimum_projection_gap':result['minimum_projection_gap'],
                      'strict_lower_bound':'1/10000','lean_compilation_performed':False},indent=2))

if __name__=='__main__':main()
