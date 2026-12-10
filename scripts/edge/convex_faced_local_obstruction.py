"""Standard-library exact replay of the restricted local-angle exclusion.

No LP solver, floating-point arithmetic, or Lean invocation is used.
"""
from fractions import Fraction as Q
from pathlib import Path
import gzip,hashlib,itertools,json,sys

if not __debug__:
    raise RuntimeError('Run this exact checker without Python optimization flags.')

ROOT=Path(__file__).resolve().parents[2]
SOURCE=ROOT/'data/vertex/minima/minima_cell_census.json.gz'
REPORT=Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/'data/edge/convex_faced_local_obstruction.json.gz'

def bits(m,n):return[v for v in range(n)if m>>v&1]
def subs(m):
    q=m
    while True:
        yield q
        if not q:break
        q=(q-1)&m

def matrices(r,S,N):
    F=r['faces'];C=[(i,v)for i,f in enumerate(F)for v in f];k=len(C);A=[];b=[];B=[];d=[]
    byv={v:[j for j,(i,w)in enumerate(C)if v==w]for v in range(r['V'])}
    for j in range(k):
        row=[0]*(k+1);row[j]=-1;row[-1]=1;A.append(row);b.append(0)
        row=[0]*(k+1);row[j]=1;A.append(row);b.append(1)
    for v in N:
        row=[0]*(k+1)
        for j in byv[v]:row[j]=-1
        row[-1]=1;A.append(row);b.append(-2)
    for v in S:
        assert len(byv[v])==4
        for omit in byv[v]:
            row=[0]*(k+1)
            for j in byv[v]:row[j]=-1
            row[omit]=0;row[-1]=1;A.append(row);b.append(-2)
    for i,f in enumerate(F):
        row=[int(ii==i)for ii,v in C]+[0];B.append(row);d.append(len(f)-2)
    return A,b,B,d

def verify_dual(r,row):
    assert row['exact_dual']['allow_flat']is True
    for name in ('strong','negative'):
        assert len(row[name])==len(set(row[name]))
        assert all(isinstance(v,int) and 0<=v<r['V'] for v in row[name])
    assert set(row['strong'])<=set(row['negative'])
    A,b,B,d=matrices(r,row['strong'],row['negative']);dual=row['exact_dual'];k=len(A[0])
    mu=[Q(0)]*len(A);nu=[Q(0)]*len(B)
    for i,x in dual['inequality_multipliers']:
        assert 0<=i<len(A) and mu[i]==0
        mu[i]=Q(x)
    for i,x in dual['equality_multipliers']:
        assert 0<=i<len(B) and nu[i]==0
        nu[i]=Q(x)
    assert all(x<=0 for x in mu)
    lhs=[sum(x*aa[j]for x,aa in zip(mu,A))+sum(x*bb[j]for x,bb in zip(nu,B))for j in range(k)]
    assert lhs==[Q(0)]*(k-1)+[Q(-1)]
    rhs=sum(x*y for x,y in zip(mu,b))+sum(x*y for x,y in zip(nu,d))
    assert rhs==Q(dual['minus_margin_lower_bound'])and rhs>=0

def tree_capabilities(r):
    n=r['V'];E=[tuple(e)for e in r['edges']];F=r['faces'];idx={e:i for i,e in enumerate(E)};opposite={}
    assert len(idx)==len(E)and all(0<=a<b<n for a,b in E)
    assert n-len(E)+len(F)==2
    assert set(E)=={tuple(sorted([a,b]))for f in F for a,b in zip(f,f[1:]+f[:1])}
    for v in range(n):
        inc=[i for i,e in enumerate(E)if v in e]
        if len(inc)!=4:continue
        adjacent=set()
        for f in F:
            if v not in f:continue
            j=f.index(v);a=idx[tuple(sorted([v,f[j-1]]))];b=idx[tuple(sorted([v,f[(j+1)%len(f)]]))]
            adjacent.add(tuple(sorted([a,b])))
        assert len(adjacent)==4 and all(sum(i in e for e in adjacent)==2 for i in inc)
        opposite[v]=[(1<<a)|(1<<b)for a,b in itertools.combinations(inc,2)if(a,b)not in adjacent]
        assert len(opposite[v])==2
    capabilities=[]
    for t in itertools.combinations(range(len(E)),n-1):
        parent=list(range(n));degree=[0]*n
        def find(v):
            while parent[v]!=v:v=parent[v]
            return v
        for i in t:
            a,b=E[i];aa,bb=find(a),find(b)
            if aa==bb:break
            parent[aa]=bb;degree[a]+=1;degree[b]+=1
        else:
            assert len({find(v)for v in range(n)})==1
            mask=sum(1<<i for i in t)
            neg=sum(1<<v for v in range(n)if degree[v]>=2)
            strong=sum(1<<v for v,pp in opposite.items()if any(mask&p==p for p in pp))
            capabilities.append((strong,neg))
    return sum(1<<v for v in opposite),capabilities

def main():
    rr=[r for r in json.loads(gzip.decompress(SOURCE.read_bytes()))['records']if r['V']<=7]
    assert len(rr)==44
    records={r['id']:r for r in rr}
    report=json.loads(gzip.decompress(REPORT.read_bytes())if REPORT.suffix=='.gz' else REPORT.read_bytes());assert not report['hits']
    assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()==report['source_census_sha256']
    if 'cell_maps' in report:
        assert report['cell_maps']==[{k:r[k]for k in ['id','V','edges','faces']}for r in rr]
    certs={};verified=0
    for row in report['excluded_minimal_patterns']:
        r=records[row['id']];verify_dual(r,row);verified+=1
        S=sum(1<<v for v in row['strong']);N=sum(1<<v for v in row['negative'])
        assert S&N==S
        certs.setdefault((row['id'],S),[]).append(N)
    patterns=0;no_tree=0;tree_count=0;budget_excluded=0
    for r in rr:
        n=r['V'];strongmax,caps=tree_capabilities(r);tree_count+=len(caps)
        for S in subs(strongmax):
            possible=set()
            for s,nc in caps:
                if S&s==S:possible.update(subs(nc))
            for add in subs(((1<<n)-1)^S):
                N=S|add;patterns+=1
                if N in possible:continue
                no_tree+=1
                if 'budget_rule' in report and 3*N.bit_count()+S.bit_count()>=3*(n-2):
                    assert sum(len(f)-2 for f in r['faces'])==2*(n-2)
                    budget_excluded+=1;continue
                assert any(nc&N==nc for nc in certs.get((r['id'],S),[])),(r['id'],S,N)
    assert patterns==report['counts']['patterns']
    assert no_tree==report['counts']['no_tree_patterns']
    out={'cell_maps':len(rr),'total_primal_spanning_trees':tree_count,'patterns_exhaustively_checked':patterns,'no_tree_patterns_excluded':no_tree,'patterns_excluded_by_total_angle_budget':budget_excluded,'exact_dual_certificates_verified':verified,'census_sha256':hashlib.sha256(SOURCE.read_bytes()).hexdigest(),'report_sha256':hashlib.sha256(REPORT.read_bytes()).hexdigest(),'arithmetic':'exact fractions and integers only','scope':'negative-curvature cut-degree requirements plus degree-four opposite-pair requirements; not all possible local-sector constraints or global unfolding'}
    print(json.dumps(out,indent=2))

if __name__=='__main__':main()
