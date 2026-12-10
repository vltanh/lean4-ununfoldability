"""Discovery only: vectorized search over planar-base octahedral bipyramids."""
import itertools,json,math,time
import numpy as np
from pathlib import Path

F=np.array([[4,i,(i+1)%4]for i in range(4)]+[[5,(i+1)%4,i]for i in range(4)])
edge_faces={}
for f,row in enumerate(F):
    for a,b in zip(row,np.roll(row,-1)):
        edge_faces.setdefault(tuple(sorted((a,b))),[]).append(f)
E=[(*fs,e)for e,fs in sorted(edge_faces.items())]
trees=[];steps=[]
for t in itertools.combinations(range(len(E)),7):
    comps=list(range(8))
    def find(a):
        while comps[a]!=a:a=comps[a]
        return a
    for e in t:
        a,b,_=E[e];a,b=find(a),find(b)
        if a==b:break
        comps[a]=b
    else:
        trees.append(t)
        adj=[[]for i in F]
        for e in t:
            a,b,hinge=E[e];adj[a].append((b,hinge));adj[b].append((a,hinge))
        placed={0};queue=[0];st=[]
        for p in queue:
            for c,(a,b)in adj[p]:
                if c in placed:continue
                ar=F[p].tolist();cr=F[c].tolist()
                ai=ar.index(a);bi=ar.index(b)
                if (ai+1)%3!=bi:a,b=b,a;ai,bi=bi,ai
                ca=cr.index(a);cb=cr.index(b);cc=3-ca-cb
                st.append((p,c,ai,bi,ca,cb,cc,a,b,int(F[c,cc])))
                placed.add(c);queue.append(c)
        steps.append(st)
steps=np.array(steps)
N=len(trees);assert N==384
rr=np.arange(N)
pairs=np.array(list(itertools.combinations(range(8),2)))

def evaluate(V,return_margins=False):
    d2=((V[:,None,:]-V[None,:,:])**2).sum(axis=-1)
    X=np.zeros((N,8,3,2))
    a,b,c=F[0];L=d2[a,b]
    al=(L+d2[a,c]-d2[b,c])/(2*L)
    be=max(0,d2[a,c]/L-al*al)**.5
    X[:,0,1,0]=L**.5;X[:,0,2,0]=al*L**.5;X[:,0,2,1]=be*L**.5
    for k in range(7):
        p,c,ai,bi,ca,cb,cc,a,b,v=steps[:,k,:].T
        A=X[rr,p,ai];B=X[rr,p,bi];d=B-A;L=d2[a,b]
        alpha=(L+d2[a,v]-d2[b,v])/(2*L)
        beta=np.sqrt(np.maximum(0,d2[a,v]/L-alpha*alpha))
        clockwise=np.stack((d[:,1],-d[:,0]),axis=-1)
        C=A+alpha[:,None]*d+beta[:,None]*clockwise
        X[rr,c,ca]=A;X[rr,c,cb]=B;X[rr,c,cc]=C
    P=X[:,pairs[:,0]];Q=X[:,pairs[:,1]]
    side=np.concatenate((np.roll(P,-1,axis=2)-P,np.roll(Q,-1,axis=2)-Q),axis=2)
    axis=np.stack((-side[:,:,:,1],side[:,:,:,0]),axis=-1)
    axis/=np.linalg.norm(axis,axis=-1)[:,:,:,None]
    pa=np.einsum('ntai,ntpi->ntap',axis,P)
    qa=np.einsum('ntai,ntpi->ntap',axis,Q)
    gaps=np.minimum(pa.max(axis=-1),qa.max(axis=-1))-np.maximum(pa.min(axis=-1),qa.min(axis=-1))
    pair_margin=gaps.min(axis=-1)
    tree_margin=pair_margin.max(axis=-1)
    safe=tree_margin<1e-7
    if return_margins:return tree_margin
    # Count valid trees, then prefer smaller number of broad separations.
    return int(safe.sum()),float(np.sum(np.minimum(tree_margin,0))),float(tree_margin.min())

def run(count=3000,seed=83916):
    rng=np.random.default_rng(seed)
    base=np.array([[0,0,0],[35,0,0],[29,1,0],[100,7,0],[37,1,3],[35,1,-.1]],float)
    best=(385,0,0);out=[];start=time.time()
    for j in range(count):
        V=base.copy()
        if j%3==0:
            V[5]=[rng.uniform(-20,120),rng.uniform(-10,15),-10**rng.uniform(-4,2)]
        elif j%3==1:
            V[5]=[rng.uniform(20,55),rng.uniform(-2,5),-10**rng.uniform(-5,1)]
        else:
            V[4]=[rng.uniform(10,80),rng.uniform(-3,7),10**rng.uniform(-4,1)]
            V[5]=[rng.uniform(10,80),rng.uniform(-3,7),-10**rng.uniform(-4,1)]
        score=evaluate(V)
        if score<best:
            best=score;out.append({'iteration':j,'score':score,'vertices':V.tolist()})
            print(json.dumps(out[-1]),flush=True)
        if best[0]==0:break
    report={'family':'two off-plane cones over the five-face obstruction base',
            'seed':seed,'sample_count':j+1,'tree_count':N,'best':out[-1],
            'records':out,'runtime_seconds':time.time()-start,
            'status':'floating-point discovery only, not a lower-bound proof'}
    (Path(__file__).resolve().parents[3]/'data/edge/discovery/oct_search_result.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items()if k!='records'}),flush=True)

if __name__=='__main__':run()
