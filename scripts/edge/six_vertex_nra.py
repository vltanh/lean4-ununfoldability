#!/usr/bin/env python3
"""Generate exact SMT-LIB infeasibility problems for the five six-vertex maps.

Relaxed mode keeps all face metrics but omits spatial intersections. In exact
mode all original polygons are triangulated for the embedding check ONLY;
all unfoldings still use intact polygons and the original dual graph.
Compact mode uses positively scaled face frames and removes three-face
trivalent fans whose endpoint faces provably never overlap.
"""
from itertools import combinations, product
from collections import Counter
import argparse

CASES = {
    'CF004': ['014','0152','0234','235','345','145'],
    'CF006': ['0213','024','125','245','034','135','345'],
    'CF007': ['034','145','235','125','035','045','1234'],
    'CF008': ['012','345','034','013','024','245','125','135'],
    'CF009': ['024','135','134','145','234','235','025','045'],
}

def op(o,*a):
    if len(a)==1 and o in ('+','*','and','or'):return str(a[0])
    if not a:return {'and':'true','or':'false','+':'0','*':'1'}[o]
    return '('+o+' '+' '.join(map(str,a))+')'
def add(*a):return op('+',*a)
def mul(*a):return op('*',*a)
def sub(a,b):return op('-',a,b)
def neg(a):return op('-',a)
def eq(a,b):return op('=',a,b)
def gt(a,b=0):return op('>',a,b)
def ge(a,b=0):return op('>=',a,b)
def lt(a,b=0):return op('<',a,b)
def conj(*a):return op('and',*a)
def disj(*a):return op('or',*a)
def vsub(a,b):return tuple(sub(x,y) for x,y in zip(a,b))
def vadd(a,b):return tuple(add(x,y) for x,y in zip(a,b))
def scale(a,b):return tuple(mul(a,x) for x in b)
def dot(a,b):return add(*(mul(x,y) for x,y in zip(a,b)))
def det(a,b):return sub(mul(a[0],b[1]),mul(a[1],b[0]))
def sqnorm(a):return dot(a,a)
def cmul(a,b):return (sub(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[0],b[1]),mul(a[1],b[0])))
def cconj(a):return (a[0],neg(a[1]))

def orient(fs):
    fs=[list(map(int,f)) for f in fs]; ans={0:fs[0]}; q=[0]
    def sides(f):return set(zip(f,f[1:]+f[:1]))
    while q:
        i=q.pop()
        for j,f in enumerate(fs):
            if i==j or len(set(ans[i])&set(f))!=2:continue
            if sides(ans[i])&sides(f):f=f[::-1]
            assert len(sides(ans[i])&{(b,a) for a,b in sides(f)})==1
            if j not in ans:ans[j]=f;q.append(j)
            else:assert ans[j]==f
    assert len(ans)==len(fs)
    return [ans[i] for i in range(len(fs))]

def enumerate_trees(fs):
    E=[(i,j) for i,j in combinations(range(len(fs)),2) if len(set(fs[i])&set(fs[j]))==2]
    for e in combinations(E,len(fs)-1):
        g=[[] for f in fs]
        for a,b in e:g[a].append(b);g[b].append(a)
        seen={0};q=[0]
        while q:
            for b in g[q.pop()]:
                if b not in seen:seen.add(b);q.append(b)
        if len(seen)==len(fs):yield g

def tree_paths(g):
    paths=[]
    for a in range(len(g)):
        q=[(a,)]
        while q:
            p=q.pop()
            if p[-1]>a and len(p)>2:paths.append(p)
            for b in g[p[-1]]:
                if b not in p:q.append(p+(b,))
    return paths

def trivalent_face_stars(fs):
    """Three-face vertex stars, for the rigorous fan pruning lemma."""
    vertices=set().union(*(set(f) for f in fs))
    stars=[frozenset(i for i,f in enumerate(fs) if v in f) for v in vertices]
    return {star for star in stars if len(star)==3}

class Smt:
    def __init__(self):self.lines=['(set-logic QF_NRA)']
    def var(self,n):self.lines.append(f'(declare-const {n} Real)');return n
    def define(self,n,e,typ='Real'):
        self.lines.append(f'(define-fun {n} () {typ} {e})');return n
    def bind(self,n,e):
        # Named variables keep polynomial degrees small and share path prefixes.
        self.var(n);self.assert_(eq(n,e));return n
    def vec(self,n,e):return tuple(self.bind(f'{n}_{j}',x) for j,x in enumerate(e))
    def assert_(self,e):self.lines.append(f'(assert {e})')


def generate(case, exact=True, limit=None, compact=False):
    if limit is not None and limit<0:raise ValueError('limit must be nonnegative')
    fs=orient(CASES[case]); m=len(fs); sm=Smt()
    # Normalize any triangular original face, which exists in every case.
    a,b,c=next(f for f in fs if len(f)==3)
    coords={a:('0','0','0'),b:('1','0','0'),c:(sm.var('xC'),sm.var('yC'),'0')}
    sm.assert_(gt('yC'))
    for i in range(6):
        if i not in coords:coords[i]=tuple(sm.var(f'p{i}_{k}') for k in range(3))
    d={}
    for i,j in combinations(range(6),2):
        d[i,j]=sm.bind(f'd{i}{j}',sqnorm(vsub(coords[i],coords[j])))
        sm.assert_(gt(d[i,j]))
    def dist(i,j):return d[tuple(sorted((i,j)))]
    # Intrinsic face frames with a consistently CCW boundary.
    local=[]; frame_scale2=[]
    for k,f in enumerate(fs):
        a,b,*tail=f
        if compact:
            # q_f is sqrt(d_ab) times an ordinary rigid face frame.
            # Its x coordinates are explicit; only its heights are variables.
            S=dist(a,b); xy={a:('0','0'),b:(S,'0')}
            for i in tail:
                x=sm.define(f'x{k}_{i}',mul('(/ 1 2)',sub(add(S,dist(a,i)),dist(b,i))))
                xy[i]=(x,sm.var(f'y{k}_{i}'))
                sm.assert_(eq(sqnorm(xy[i]),mul(S,dist(a,i))))
            for i,j in combinations(tail,2):
                sm.assert_(eq(dot(xy[i],xy[j]),mul('(/ 1 2)',S,sub(add(dist(a,i),dist(a,j)),dist(i,j)))))
            frame_scale2.append(S)
        else:
            ell=sm.var(f'l{k}')
            sm.assert_(gt(ell));sm.assert_(eq(mul(ell,ell),dist(a,b)))
            xy={a:('0','0'),b:(ell,'0')}
            for i in tail:xy[i]=(sm.var(f'x{k}_{i}'),sm.var(f'y{k}_{i}'))
            for i,j in combinations(f,2):sm.assert_(eq(sqnorm(vsub(xy[i],xy[j])),dist(i,j)))
            frame_scale2.append('1')
        for i,j in zip(f,f[1:]+f[:1]):
            for k0 in f:
                if k0 not in (i,j):sm.assert_(ge(det(vsub(xy[j],xy[i]),vsub(xy[k0],xy[i]))))
        sm.assert_(disj(*(gt(xy[i][1]) for i in tail)))
        local.append(xy)
    if exact:
        # Each quad has at least one positive-area diagonal triangulation.
        # Branch on the choices; the triangles are only for embeddedness.
        splits=[]
        for f in fs:
            if len(f)==3:splits.append([[tuple(f)]])
            else:
                a,b,c,d0=f
                splits.append([[(a,b,c),(a,c,d0)],[(a,b,d0),(b,c,d0)]])
        branches=[]
        for bi,triangulation in enumerate(product(*splits)):
            constraints=[]
            for k,ts in enumerate(triangulation):
                xy=local[k]
                for a,b,c in ts:constraints.append(gt(det(vsub(xy[b],xy[a]),vsub(xy[c],xy[a]))))
            for i,j in combinations(range(m),2):
                for ti,A in enumerate(triangulation[i]):
                    for tj,B in enumerate(triangulation[j]):
                        prefix=f's{bi}_{i}_{j}_{ti}_{tj}'
                        n=tuple(sm.var(prefix+f'_{k}') for k in range(3)); off=sm.var(prefix+'_o')
                        common=set(A)&set(B)
                        def val(v):return add(dot(n,coords[v]),off)
                        constraints += [eq(val(v),0) for v in sorted(common)]
                        constraints += [gt(val(v)) for v in A if v not in common]
                        constraints += [lt(val(v)) for v in B if v not in common]
            branches.append(conj(*constraints))
        sm.assert_(disj(*branches))
    # Transition p=(r*q+t)/D. D is the positive squared hinge length in
    # the source frame (which is itself scaled in compact mode).
    # No variable divisions or trigonometric functions.
    trans={}
    for i,j in combinations(range(m),2):
        common=sorted(set(fs[i])&set(fs[j]))
        if len(common)!=2:continue
        a,b=common
        for f,g in [(i,j),(j,i)]:
            p,q=local[f],local[g]
            tag=f'h{f}_{g}'
            D=sm.define(tag+'d',mul(frame_scale2[g],dist(a,b))) if compact else dist(a,b)
            r=sm.vec(tag+'r',cmul(vsub(p[b],p[a]),cconj(vsub(q[b],q[a]))))
            t=sm.vec(tag+'t',vsub(scale(D,p[a]),cmul(r,q[a])))
            trans[f,g]=(r,t,D)
    cache={}
    def develop(path):
        if path not in cache:
            if len(path)==2:cache[path]=trans[path]
            else:
                r,t,D=develop(path[:-1]);u,v,E=trans[path[-2:]]
                tag='p'+'_'.join(map(str,path))
                cache[path]=(sm.vec(tag+'r',cmul(r,u)),sm.vec(tag+'t',vadd(cmul(r,v),scale(E,t))),sm.bind(tag+'d',mul(D,E)))
        return cache[path]
    trees=list(enumerate_trees(fs)); pathlists=[tree_paths(g) for g in trees]
    if limit is not None:pathlists=pathlists[:limit]
    if compact:
        stars=trivalent_face_stars(fs)
        pathlists=[[p for p in paths if not (len(p)==3 and frozenset(p) in stars)] for paths in pathlists]
    paths=sorted(set(p for lst in pathlists for p in lst),key=lambda p:(len(p),p)); bad={}
    for path in paths:
        i,j=path[0],path[-1];r,t,D=develop(path);tag='b'+'_'.join(map(str,path))
        A={v:scale(D,local[i][v]) for v in fs[i]}
        B={v:sm.vec(tag+f'_v{v}',vadd(cmul(r,local[j][v]),t)) for v in fs[j]}
        # Both polygons now have the same positive scale, D.
        tests=[]
        for f,X,Y in [(fs[i],A,B),(fs[j],B,A)]:
            for a,b in zip(f,f[1:]+f[:1]):
                # Every candidate separating edge must fail: at least one
                # vertex of the other polygon is strictly on its inside side.
                tests.append(disj(*(gt(det(vsub(X[b],X[a]),vsub(v,X[a]))) for v in Y.values())))
        bad[path]=sm.define(tag,conj(*tests),'Bool')
    for lst in pathlists:sm.assert_(disj(*(bad[p] for p in lst)))
    sm.lines.append('(check-sat)')
    return '\n'.join(sm.lines)+'\n',len(trees),len(paths),dict(Counter(len(p)-1 for p in paths))

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('case',choices=CASES);ap.add_argument('--relaxed',action='store_true');ap.add_argument('--compact',action='store_true',help='use scaled face frames and prune provably safe trivalent fans');ap.add_argument('--limit',type=int);ap.add_argument('-o','--output',required=True);args=ap.parse_args()
    if args.limit is not None and args.limit<0:ap.error('--limit must be nonnegative')
    s,*info=generate(args.case,not args.relaxed,args.limit,args.compact);open(args.output,'w').write(s);print(args.case,info,len(s))
