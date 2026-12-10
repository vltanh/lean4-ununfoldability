import numpy as np, itertools, math

FACES=[(0,1,3),(1,2,3),(2,0,3),(1,0,4),(2,1,4),(0,2,4)]
EDGES=sorted(set(tuple(sorted((f[i],f[(i+1)%3]))) for f in FACES for i in range(3)))

def tree(es):
    cs=[{i} for i in range(5)]
    for a,b in es:
        ia=next(i for i,s in enumerate(cs) if a in s)
        ib=next(i for i,s in enumerate(cs) if b in s)
        if ia==ib: return False
        cs[ia]|=cs[ib];cs.pop(ib)
    return True

CUTS=[frozenset(es) for es in itertools.combinations(EDGES,4) if tree(es)]

def unfold(p,cut):
    lengths=np.linalg.norm(p[:,None,:]-p[None,:,:],axis=2)
    adj=[[] for f in FACES]
    for i,j in itertools.combinations(range(6),2):
        e=set(FACES[i])&set(FACES[j])
        if len(e)==2 and tuple(sorted(e)) not in cut:
            adj[i].append(j);adj[j].append(i)
    out=[None]*6
    a,b,c=FACES[0];d=lengths[a,b];x=(d*d+lengths[a,c]**2-lengths[b,c]**2)/(2*d)
    out[0]={a:np.array([0.,0.]),b:np.array([d,0.]),c:np.array([x,math.sqrt(max(0,lengths[a,c]**2-x*x))])}
    todo=[0]
    while todo:
        i=todo.pop()
        for j in adj[i]:
            if out[j] is not None: continue
            a,b=sorted(set(FACES[i])&set(FACES[j]));c=next(x for x in FACES[j] if x not in (a,b));dold=next(x for x in FACES[i] if x not in(a,b))
            A=out[i][a];B=out[i][b];D=out[i][dold];v=B-A;L=lengths[a,b];t=v/L;n=np.array([-t[1],t[0]])
            sign=1 if np.dot(D-A,n)>0 else -1
            x=(L*L+lengths[a,c]**2-lengths[b,c]**2)/(2*L);h=math.sqrt(max(0,lengths[a,c]**2-x*x))
            out[j]={a:A,b:B,c:A+x*t-sign*h*n};todo.append(j)
    return [np.array([o[x] for x in f]) for o,f in zip(out,FACES)]

def overlap(a,b,tol=1e-8):
    for p in (a,b):
        for i in range(3):
            v=p[(i+1)%3]-p[i];n=np.array([-v[1],v[0]]);u=a@n;w=b@n
            if min(u.max(),w.max())-max(u.min(),w.min())<=tol*np.linalg.norm(n):return False
    return True

def net(p,cut):
    q=unfold(p,cut)
    return not any(overlap(q[i],q[j]) for i,j in itertools.combinations(range(6),2))

def orbits():
    perms=[]
    for abc in itertools.permutations(range(3)):
        for de in ((3,4),(4,3)):perms.append(abc+de)
    canon=lambda cut:min(tuple(sorted(tuple(sorted((p[a],p[b]))) for a,b in cut)) for p in perms)
    keys=sorted(set(canon(c) for c in CUTS))
    return [[i for i,c in enumerate(CUTS) if canon(c)==k] for k in keys],keys

if __name__=='__main__':
    rng=np.random.default_rng(20261210);obs,keys=orbits();print('trees',len(CUTS),'orbits',len(obs),[len(o) for o in obs],flush=True)
    counts=np.zeros(len(obs),int); fail=[];best=100
    for k in range(2000):
        p=np.zeros((5,3));p[0]=[0,0,0];p[1]=[1,0,0];p[2]=[rng.uniform(-2,2),10**rng.uniform(-2,1),0]
        p[3:,:2]=rng.normal(size=(2,2))*10**rng.uniform(-1,1)
        p[3:,2]=10**rng.uniform(-3,1,size=2)*np.array([1,-1])
        if k%2:
            bary=rng.dirichlet(np.ones(4));p[4]=bary@p[:4]
        good=[i for i,c in enumerate(CUTS) if net(p,c)]
        if len(good)<best:best=len(good);np.save('best.npy',p);print('best',k,best,good,flush=True)
        for j,o in enumerate(obs):counts[j]+=bool(set(o)&set(good))
        if not good:fail.append(p);break
        if k%100==0:print(k,counts.tolist(),flush=True)
    print('keys',keys,'counts',counts.tolist(),'fail',fail,flush=True)
