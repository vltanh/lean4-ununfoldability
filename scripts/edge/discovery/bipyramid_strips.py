from bipyramid_search import *
import json

obs,keys=orbits(); strips=[CUTS[i] for i in obs[6]]
rng=np.random.default_rng(712)
best=13
for k in range(20000):
    p=np.zeros((5,3));p[1]=[1,0,0];p[2]=[rng.uniform(-10,10),10**rng.uniform(-5,2),0]
    p[3:,:2]=rng.normal(size=(2,2))*10**rng.uniform(-3,3)
    p[3:,2]=10**rng.uniform(-5,3,size=2)*np.array([1,-1])
    good=[i for i,c in enumerate(strips) if net(p,c)]
    if len(good)<best:
        best=len(good);print('best',k,best,p.tolist(),flush=True)
        np.save('strip_best.npy',p)
    if not good:
        print('FAIL',k,p.tolist(),flush=True);break
    if k%1000==0:print('done',k,flush=True)
