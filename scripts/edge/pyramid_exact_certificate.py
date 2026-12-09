"""Independent exact-rational interval certificate for a five-face pyramid.

Every arithmetic operation is Fraction arithmetic; square root enclosures use
integer isqrt and are checked by squaring. Strict planar separating-axis
inequalities certify a positive-area overlap for every dual spanning tree.
"""
from fractions import Fraction as F
from math import isqrt
from itertools import combinations
from pathlib import Path
import json

VERTICES=[(0,0,0),(35,0,0),(29,1,0),(100,7,0),(37,1,3)]
FACES=[(0,1,2,3),(1,0,4),(2,1,4),(3,2,4),(0,3,4)]
BITS=24
ROOTS={}

def I(x):return (F(x),F(x))
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def neg(a):return (-a[1],-a[0])
def sub(a,b):return add(a,neg(b))
def mul(a,b):
    z=[x*y for x in a for y in b]
    return min(z),max(z)
def scale(a,c):return mul(a,I(c))
def sqrt_interval(q):
    assert q>0
    s=1<<BITS
    n=isqrt((q.numerator*s*s)//q.denominator)
    lo=F(n,s);hi=F(n+1,s)
    assert lo*lo<=q<=hi*hi
    return lo,hi

def norm2(v):return sum(F(x)*x for x in v)
def sqdist(a,b):return norm2([x-y for x,y in zip(a,b)])
def vadd(a,b):return tuple(add(x,y) for x,y in zip(a,b))
def vsub(a,b):return tuple(sub(x,y) for x,y in zip(a,b))
def vscale(a,c):return tuple(mul(x,c) for x in a)
def cross(a,b):return sub(mul(a[0],b[1]),mul(a[1],b[0]))
def orient(a,b,c):return cross(vsub(b,a),vsub(c,a))

DUAL=[]
SHARED={}
for i,j in combinations(range(5),2):
    shared=set(FACES[i])&set(FACES[j])
    if len(shared)==2:
        DUAL.append((i,j));SHARED[(i,j)]=shared

def connected(t):
    parent=list(range(5))
    def find(x):
        while parent[x]!=x:x=parent[x]
        return x
    for a,b in t:
        a,b=find(a),find(b)
        if a==b:return False
        parent[a]=b
    return len({find(x) for x in range(5)})==1
TREES=[t for t in combinations(DUAL,4) if connected(t)]
assert len(TREES)==45

def unfold(t,vertices=VERTICES):
    maps={0:{i:(I(vertices[i][0]),I(vertices[i][1])) for i in range(4)}}
    queue=[0]
    while queue:
        p=queue.pop(0)
        for edge in t:
            if p not in edge:continue
            q=edge[0]+edge[1]-p
            if q in maps:continue
            common=SHARED[tuple(sorted((p,q)))]
            pf=FACES[p]
            a,b=next((pf[k],pf[(k+1)%len(pf)]) for k in range(len(pf))
                     if {pf[k],pf[(k+1)%len(pf)]}==common)
            c=next(x for x in FACES[q] if x not in common)
            lab=sqdist(vertices[a],vertices[b])
            lac=sqdist(vertices[a],vertices[c]);lbc=sqdist(vertices[b],vertices[c])
            alpha=(lab+lac-lbc)/(2*lab)
            beta2=lac/lab-alpha*alpha
            beta=sqrt_interval(beta2)
            ROOTS[(a,b,c)]=(alpha,beta2,beta)
            A=maps[p][a];B=maps[p][b];d=vsub(B,A)
            clockwise=(d[1],neg(d[0]))
            C=vadd(vadd(A,vscale(d,I(alpha))),vscale(clockwise,beta))
            maps[q]={a:A,b:B,c:C};queue.append(q)
    assert len(maps)==5
    tris=[tuple(maps[0][i] for i in (0,1,2)),tuple(maps[0][i] for i in (0,2,3))]
    tris.extend(tuple(maps[f][i] for i in FACES[f]) for f in range(1,5))
    assert all(orient(*tr)[0]>0 for tr in tris)
    return tris

def collision_witness(p,q):
    # Standard separating-axis theorem: on each of the six edge-normal
    # axes, certify both strict inequalities between the support extrema.
    # Every selected pair certifies one strict inequality directly, avoiding
    # any reliance on rounded comparisons or approximate contact tests.
    witnesses=[];margins=[]
    for t in (p,q):
        for i in range(3):
            e=vsub(t[(i+1)%3],t[i])
            for u,v in ((p,q),(q,p)):
                vals=[(cross(e,vsub(u[j],v[k]))[0],j,k)
                      for j in range(3) for k in range(3)]
                z,j,k=max(vals)
                if z<=0:return None
                witnesses.append((j,k));margins.append(z)
    return witnesses,min(margins)

def certificate(vertices=VERTICES):
    out=[]
    for i,t in enumerate(TREES):
        tris=unfold(t,vertices)
        for a,b in combinations(range(6),2):
            if (a,b)==(0,1):continue
            w=collision_witness(tris[a],tris[b])
            if w:
                out.append({'tree_index':i,'hinges':t,'triangles':(a,b),'witness_vertices':w[0],
                            'determinant_lower_bound':str(F(w[1].numerator*1000000//w[1].denominator,1000000))})
                break
        else:
            print('NO_CERTIFIED_COLLISION',i,t,flush=True)
            return None
    return out

def check_base(vertices):
    a,b,c,d=vertices[:4]
    def cc(p,q,r):return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])
    z=[cc(a,b,c),cc(b,d,c),cc(d,a,c)]
    assert all(x>0 for x in z)
    assert vertices[4][2]!=0
    return z

if __name__=='__main__':
    print('BASE_INTERIOR_DETERMINANTS',check_base(VERTICES))
    cert=certificate()
    if cert is None:raise SystemExit(1)
    print('CERTIFIED_ALL',len(cert))
    print('MIN_CERTIFIED_DETERMINANT',min(F(c['determinant_lower_bound']) for c in cert))
    print('COLLISION_PAIRS',[(c['tree_index'],c['triangles']) for c in cert])
    out={'vertices':VERTICES,'faces':FACES,'precision_bits':BITS,
         'base_interior_determinants':check_base(VERTICES),'nets':cert,
         'roots':[{'edge_and_vertex':k,'alpha':str(a),'beta_squared':str(q),
                   'sqrt_interval':[str(x) for x in iv]} for k,(a,q,iv) in sorted(ROOTS.items())]}
    path = Path(__file__).resolve().parents[2] / "data/edge/pyramid_5vertex_exact_certificate.json"
    path.write_text(json.dumps(out, indent=2))
