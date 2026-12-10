#!/usr/bin/env python3
"""Independent numerical regression checks for the exact SMT generator.

This is an implementation check, not a solver or a universal proof. It uses
100-digit Decimal arithmetic, evaluates the actual emitted SMT expressions,
and compares every path with independent circle-intersection development and
convex polygon clipping. No third-party packages or Lean are involved.
"""
from decimal import Decimal as D, getcontext
import re

from six_vertex_nra import CASES, enumerate_trees, generate, orient, tree_paths, trivalent_face_stars

getcontext().prec = 100
EPS = D('1e-40')
FIXTURES = {
    'CF004': [(0,0,0),(500,10,0),(50,0,0),(1250,-20,10),(600,-10,5),(140,1,0)],
    'CF006': [(-1,0,0),(1,0,0),(0,1,0),(0,-1,0),('-0.2',0,1),('0.2',0,1)],
    'CF007': [(-1,'0.3','0.5'),(1,0,0),(1,1,0),(0,1,0),(0,0,0),(0,0,1)],
    'CF008': [(1,0,0),(0,1,0),(0,0,1),(0,0,-1),(0,-1,0),(-1,0,0)],
    'CF009': [(1,0,0),(0,-1,0),(0,1,0),(-1,0,0),(0,0,0),(0,0,1)],
}
WEAK_FIXTURES = {
    'CF004': [(0,0,0),(3,1,0),(1,1,0),(1,1,1),(0,0,1),(2,1,0)],
    'CF006': [(-1,0,0),(1,0,0),(0,0,0),(0,-1,0),('-0.2',0,1),('0.2',0,1)],
    'CF007': [(-1,'0.3','0.5'),(1,0,0),('0.5','0.5',0),(0,1,0),(0,0,0),(0,0,1)],
}
COUNTS = {
    'CF004': (130,176,164), 'CF006': (224,282,276),
    'CF007': (209,272,263), 'CF008': (384,432,432),
    'CF009': (336,406,400),
}

def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def scale(s,a): return tuple(s*x for x in a)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def norm(a): return dot(a,a).sqrt()
def det(a,b): return a[0]*b[1]-a[1]*b[0]
def cross(a,b): return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])

def basis(V,f):
    a,b = f[:2]
    edge = sub(V[b],V[a]); length = norm(edge); u = scale(1/length,edge)
    for i in f[2:]:
        w = sub(V[i],V[a]); transverse = sub(w,scale(dot(w,u),u))
        if norm(transverse)>EPS:
            return u,scale(1/norm(transverse),transverse),length
    raise AssertionError('degenerate fixture face')

def normalize(V,fs):
    f = next(f for f in fs if len(f)==3); a,b,c = f
    u,v,length = basis(V,f); w = cross(u,v)
    ans = [tuple(dot(sub(p,V[a]),e)/length for e in (u,v,w)) for p in V]
    ans[a] = (D(0),D(0),D(0)); ans[b] = (D(1),D(0),D(0))
    ans[c] = (ans[c][0],ans[c][1],D(0))
    return ans,(a,b,c)

def face_frame(V,f):
    u,v,length = basis(V,f); origin = V[f[0]]
    q = {i:(dot(sub(V[i],origin),u),dot(sub(V[i],origin),v)) for i in f}
    q[f[0]] = (D(0),D(0)); q[f[1]] = (length,D(0))
    return q,length

def independent_development(V,fs,path):
    X,_ = face_frame(V,fs[path[0]])
    for i,j in zip(path,path[1:]):
        a,b = sorted(set(fs[i])&set(fs[j]))
        if (fs[i].index(a)+1)%len(fs[i])!=fs[i].index(b): a,b = b,a
        A,B = X[a],X[b]; edge = sub(B,A); length = norm(edge)
        u = scale(1/length,edge); right = (u[1],-u[0]); Y = {a:A,b:B}
        for k in fs[j]:
            if k in (a,b): continue
            da = dot(sub(V[k],V[a]),sub(V[k],V[a]))
            db = dot(sub(V[k],V[b]),sub(V[k],V[b]))
            x = (da+length*length-db)/(2*length); y2 = da-x*x
            assert y2>=-EPS
            Y[k] = add(A,add(scale(x,u),scale(max(D(0),y2).sqrt(),right)))
        X = Y
    return X

def intersection_area(A,B):
    polygon = A[:]
    for u,v in zip(B,B[1:]+B[:1]):
        result = []; edge = sub(v,u)
        for a,b in zip(polygon,polygon[1:]+polygon[:1]):
            da,db = det(edge,sub(a,u)),det(edge,sub(b,u))
            if abs(da)<EPS: da=D(0)
            if abs(db)<EPS: db=D(0)
            if (da>=0)!=(db>=0):
                result.append(add(a,scale(da/(da-db),sub(b,a))))
            if db>=0: result.append(b)
        polygon = result
        if not polygon: return D(0)
    return abs(sum(det(a,b) for a,b in zip(polygon,polygon[1:]+polygon[:1])))/2

def parse(line):
    tokens = iter(re.findall(r'\(|\)|[^\s()]+',line))
    def read(token):
        if token!='(': return token
        result=[]
        for token in tokens:
            if token==')': return result
            result.append(read(token))
        raise AssertionError('unterminated SMT expression')
    result=read(next(tokens)); assert next(tokens,None) is None
    return result

def evaluate(expr,env,eps=EPS):
    if isinstance(expr,str):
        if expr=='true': return True
        if expr=='false': return False
        if expr in env: return env[expr]
        return D(expr)
    op,*args=expr; vals=[evaluate(a,env,eps) for a in args]
    if op=='+': return sum(vals)
    if op=='*':
        ans=D(1)
        for value in vals: ans*=value
        return ans
    if op=='-': return -vals[0] if len(vals)==1 else vals[0]-vals[1]
    if op=='/': return vals[0]/vals[1]
    if op=='=': return abs(vals[0]-vals[1])<=eps*(1+abs(vals[0])+abs(vals[1]))
    if op=='>': return vals[0]-vals[1]>eps
    if op=='>=': return vals[0]-vals[1]>=-eps
    if op=='<': return vals[0]-vals[1]<-eps
    if op=='and': return all(vals)
    if op=='or': return any(vals)
    raise AssertionError(op)

def check(case,compact,fixture=None):
    fs=orient(CASES[case]); V=[tuple(D(x) for x in p) for p in (FIXTURES[case] if fixture is None else fixture)]
    V,(a,b,c)=normalize(V,fs); env={'xC':V[c][0],'yC':V[c][1]}
    for i,p in enumerate(V):
        if i not in (a,b,c): env.update({f'p{i}_{k}':x for k,x in enumerate(p)})
    for k,f in enumerate(fs):
        q,length=face_frame(V,f)
        if not compact: env[f'l{k}']=length
        for i in f[2:]:
            if not compact: env[f'x{k}_{i}']=q[i][0]
            env[f'y{k}_{i}']=q[i][1]*(length if compact else 1)
    emitted,ntrees,npaths,_=generate(case,exact=False,compact=compact)
    assert (ntrees,npaths)==(COUNTS[case][0],COUNTS[case][2 if compact else 1])
    trees=list(enumerate_trees(fs)); final_clauses=[]; max_error=D(0); bad={}
    for line in emitted.splitlines():
        command=parse(line); kind=command[0]
        if kind in ('set-logic','declare-const','check-sat'): continue
        if kind=='assert':
            expression=command[1]
            if isinstance(expression,list) and expression[0]=='=' and isinstance(expression[1],str) and expression[1] not in env:
                env[expression[1]]=evaluate(expression[2],env)
            elif isinstance(expression,str) or (isinstance(expression,list) and expression[0]=='or' and all(isinstance(x,str) and x.startswith('b') for x in expression[1:])):
                final_clauses.append(expression)
            else:
                assert evaluate(expression,env), (case,compact,'metric/convexity assertion',expression)
        elif kind=='define-fun':
            _,name,_,typ,expression=command
            if typ!='Bool':
                env[name]=evaluate(expression,env); continue
            path=tuple(map(int,name[1:].split('_'))); prefix='p'+'_'.join(map(str,path))
            denominator=env[prefix+'d']; first_edge=fs[path[0]][:2]
            frame2=dot(sub(V[first_edge[1]],V[first_edge[0]]),sub(V[first_edge[1]],V[first_edge[0]])) if compact else D(1)
            env[name]=evaluate(expression,env,EPS*denominator*denominator*frame2)
            independent=independent_development(V,fs,path); root,_=face_frame(V,fs[path[0]])
            for vertex in fs[path[-1]]:
                actual=tuple(env[f'{name}_v{vertex}_{k}']/(denominator*frame2.sqrt()) for k in range(2))
                max_error=max(max_error,norm(sub(actual,independent[vertex])))
            area=intersection_area([root[v] for v in fs[path[0]]],[independent[v] for v in fs[path[-1]]])
            assert env[name]==(area>EPS), (case,compact,path,'overlap predicate',env[name],area)
            bad[path]=env[name]
        else: raise AssertionError(kind)
    assert max_error<D('1e-35'),(case,compact,max_error)
    assert len(final_clauses)==len(trees)
    if not compact:
        stars=trivalent_face_stars(fs)
        assert all(not value for path,value in bad.items() if len(path)==3 and frozenset(path) in stars)
    failed=sum(evaluate(clause,env) for clause in final_clauses)
    independent_failed=sum(any(bad.get(p,False) for p in tree_paths(t)) for t in trees)
    assert failed==independent_failed
    return npaths,failed,max_error

if __name__=='__main__':
    for case in CASES:
        ordinary=check(case,False); compact=check(case,True)
        assert ordinary[1]==compact[1],(case,'tree outcomes changed')
        print(f'{case}: {ordinary[0]} -> {compact[0]} predicates; all {COUNTS[case][0]} tree outcomes agree; max coordinate error {max(ordinary[2],compact[2]):.2E}')
    for case,fixture in WEAK_FIXTURES.items():
        ordinary=check(case,False,fixture); compact=check(case,True,fixture)
        assert ordinary[1]==compact[1],(case,'weak-corner tree outcomes changed')
        print(f'{case} with a flat quadrilateral corner: all tree outcomes agree; max coordinate error {max(ordinary[2],compact[2]):.2E}')
    print('PASS: emitted expressions, independent developments, clipping, pruning, and tree clauses agree on five ordinary and three flat-corner fixtures. This is not a universal proof.')
