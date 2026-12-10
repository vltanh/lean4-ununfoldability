"""Untrusted generator; all exported inequalities are rechecked by Lean.

No Python output is an axiom of the formal proof.  Fractions and integer square
roots suffice for the independent replay as well as certificate generation.
"""
from fractions import Fraction as F
from math import isqrt
from itertools import combinations
from pathlib import Path
import json

VERTICES = [(0,0,0),(35,0,0),(29,1,0),(100,7,0),(37,1,3)]
FACES = [(0,1,2,3),(1,0,4),(2,1,4),(3,2,4),(0,3,4)]
DUAL = [(0,1),(0,2),(0,3),(0,4),(1,2),(1,4),(2,3),(3,4)]
BITS = 24
SCALE = 1 << BITS

def exact(q): return F(q),F(q)
def add(a,b): return a[0]+b[0],a[1]+b[1]
def neg(a): return -a[1],-a[0]
def sub(a,b): return add(a,neg(b))
def mul(a,b):
    z = [x*y for x in a for y in b]
    return min(z),max(z)
def div(a,b):
    assert b[0]>0
    return mul(a,(1/b[1],1/b[0]))
def widen(a):
    return F(a[0]*SCALE//1,SCALE), F(-(-a[1]*SCALE//1),SCALE)
def sqrt_box(a):
    assert a[0]>=0
    lo=isqrt(a[0].numerator*SCALE*SCALE//a[0].denominator)
    hi=isqrt(a[1].numerator*SCALE*SCALE//a[1].denominator)+1
    r=F(lo,SCALE),F(hi,SCALE)
    assert r[0]**2<=a[0]<=a[1]<=r[1]**2
    return r
def pdiff(a,b): return tuple(sub(x,y) for x,y in zip(a,b))
def orient(a,b,c):
    u,v=pdiff(b,a),pdiff(c,a)
    return sub(mul(u[0],v[1]),mul(u[1],v[0]))

def rooted_tree(edges):
    par={0:0}; order=[0]
    for p in order:
        for a,b in edges:
            if p not in (a,b):continue
            q=a+b-p
            if q not in par:
                par[q]=p; order.append(q)
    if len(par)<5:return None
    return tuple(par[i] for i in range(1,5)),order[1:]

TREES=[]
for edges in combinations(DUAL,4):
    tree=rooted_tree(edges)
    if tree is not None:TREES.append((edges,*tree))
assert len(TREES)==45

def hinge(p,f):
    common=set(FACES[p])&set(FACES[f])
    assert len(common)==2
    pf=FACES[p]
    a,b=next((pf[k],pf[(k+1)%len(pf)]) for k in range(len(pf))
             if {pf[k],pf[(k+1)%len(pf)]}==common)
    c=next(v for v in FACES[f] if v not in common)
    return a,b,c

def length_coeff(a,b):
    d=[x-y for x,y in zip(VERTICES[b],VERTICES[a])]
    return d[0]**2,d[1]**2+d[2]**2
def linear(a,b,r): return add(exact(a),mul(exact(b),r))
def length(a,b,r): return linear(*length_coeff(a,b),r)
def gram_coeff(a,b,c):
    u=[x-y for x,y in zip(VERTICES[b],VERTICES[a])]
    v=[x-y for x,y in zip(VERTICES[c],VERTICES[a])]
    w=[u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0]]
    return w[1]**2+w[2]**2,w[0]**2

def triangle_step(a,b,c,r,A,B):
    lab=length(a,b,r)
    alpha=div(sub(add(lab,length(a,c,r)),length(b,c,r)),mul(exact(2),lab))
    rt=sqrt_box(linear(*gram_coeff(a,b,c),r))
    sigma=div(rt,lab)
    dx,dy=pdiff(B,A)
    X=add(add(A[0],mul(alpha,dx)),mul(mul(r,sigma),dy))
    Y=sub(add(A[1],mul(alpha,dy)),mul(sigma,dx))
    return (widen(X),widen(Y)),rt

def develop(tree,r):
    edges,parents,order=tree
    maps={0:{i:(exact(VERTICES[i][0]),exact(VERTICES[i][1])) for i in range(4)}}
    thirds={};roots={}
    for f in order:
        p=parents[f-1]
        a,b,c=hinge(p,f)
        A=maps[p][a];B=maps[p][b]
        C,rt=triangle_step(a,b,c,r,A,B)
        maps[f]={a:A,b:B,c:C}; thirds[f]=C; roots[f]=rt
    triangles=[tuple(maps[0][v] for v in (0,1,2)),tuple(maps[0][v] for v in (0,2,3))]
    triangles.extend(tuple(maps[f][v] for v in FACES[f]) for f in range(1,5))
    return triangles,thirds,roots

def midpoint(p):return tuple((a+b)/2 for a,b in p)
def determinant(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def clip(p,q):
    p=list(p)
    for i in range(3):
        a,b=q[i],q[(i+1)%3]
        out=[]
        if not p:return []
        for k,u in enumerate(p):
            v=p[(k+1)%len(p)]
            du,dv=determinant(a,b,u),determinant(a,b,v)
            if du>=0:out.append(u)
            if (du<0<dv) or (dv<0<du):
                t=du/(du-dv)
                out.append(tuple(x+t*(y-x) for x,y in zip(u,v)))
        p=out
    return p

def find_witness(tris,center_tris):
    best=None
    for a,b in combinations(range(6),2):
        if (a,b)==(0,1):continue
        poly=clip([midpoint(p) for p in center_tris[a]],
                  [midpoint(p) for p in center_tris[b]])
        if len(poly)<3:continue
        center=[sum(v[k] for v in poly)/len(poly) for k in range(2)]
        x=tuple(F(round(c*1000),1000) for c in center)
        X=tuple(exact(q) for q in x)
        lo=min(orient(t[i],t[(i+1)%3],X)[0] for t in (tris[a],tris[b]) for i in range(3))
        if lo>0 and (best is None or lo>best[-1]):best=(a,b,x,lo)
    return best

def check_cell(lo,hi):
    r=(F(lo),F(hi));mid=exact((r[0]+r[1])/2)
    rows=[]
    for index,tree in enumerate(TREES):
        tris,thirds,roots=develop(tree,r)
        center_tris,*_=develop(tree,mid)
        witness=find_witness(tris,center_tris)
        if witness is None:return None,index
        a,b,x,bound=witness
        rows.append(dict(tree=index,parents=tree[1],thirds=thirds,roots=roots,
                         triangles=[a,b],point=x,margin=bound))
    return rows,None

def serial(x):
    if isinstance(x,F):return str(x)
    if isinstance(x,dict):return {str(k):serial(v) for k,v in x.items()}
    if isinstance(x,(list,tuple)):return [serial(v) for v in x]
    return x

def generate():
    stack=[(F(0),F(1),0)];out=[];attempts=0
    while stack:
        lo,hi,depth=stack.pop()
        rows,failed=check_cell(lo,hi);attempts+=1
        if rows is None:
            assert depth<20,(lo,hi,failed)
            mid=(lo+hi)/2
            stack.extend([(mid,hi,depth+1),(lo,mid,depth+1)])
        else:
            out.append(dict(lo=lo,hi=hi,rows=rows))
            if len(out)%20==0:print('accepted',len(out),'through',hi,'pending',len(stack),flush=True)
    compact=[]
    for c in out:
        roots=c['rows'][0]['roots']
        assert all(row['roots']==roots for row in c['rows'])
        compact.append(dict(range=[c['lo'],c['hi']],
            roots=[roots[i] for i in range(1,5)],
            witnesses=[dict(triangles=row['triangles'],point=row['point']) for row in c['rows']]))
    data=dict(schema='ununfoldability.family-certificate.v1',bits=BITS,
              parents=[tree[1] for tree in TREES],cells=compact)
    path=(Path(__file__).resolve().parents[2] / 'data/edge/family_certificate.json')
    path.write_text(json.dumps(serial(data),separators=(',',':'))+'\n')
    print('CERTIFIED',len(out),'cells',45*len(out),'tree/cell cases',attempts,'attempts',path.stat().st_size,'bytes',flush=True)

def verify():
    """Replay the compact file using exact arithmetic, without witness search."""
    data=json.loads((Path(__file__).resolve().parents[2] / 'data/edge/family_certificate.json').read_text())
    assert data['schema']=='ununfoldability.family-certificate.v1'
    assert data['bits']==BITS
    assert data['parents']==[list(tree[1]) for tree in TREES]
    previous=F(0); checked=0
    for cell in data['cells']:
        lo,hi=map(F,cell['range'])
        assert lo==previous and lo<hi<=1
        previous=hi
        assert len(cell['witnesses'])==45
        for tree,w in zip(TREES,cell['witnesses']):
            tris,_,roots=develop(tree,(lo,hi))
            assert [[str(q) for q in roots[i]] for i in range(1,5)]==cell['roots']
            a,b=w['triangles']
            assert 0<=a<b<6 and (a,b)!=(0,1)
            point=tuple(exact(F(q)) for q in w['point'])
            assert all(orient(t[i],t[(i+1)%3],point)[0]>0
                       for t in (tris[a],tris[b]) for i in range(3))
            checked+=1
    assert previous==1
    print('EXACT_REPLAY_PASSED',len(data['cells']),'cells',checked,'tree/cell cases',flush=True)

if __name__=='__main__':
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verify', action='store_true', help='replay the saved certificate')
    parser.add_argument('--probe', action='store_true', help='test at selected parameters')
    args = parser.parse_args()
    if args.verify:
        verify()
    elif args.probe:
        for x in [F(0),F(1,4),F(1,2),F(3,4),F(1)]:
            rows,failed=check_cell(x,x)
            print(x,'PASS' if rows else f'FAIL {failed}',min(row['margin'] for row in rows) if rows else '',flush=True)
    else:
        generate()
