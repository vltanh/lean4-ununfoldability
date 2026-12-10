"""Further numerical discovery; no completeness claim."""
import json,math,time
from pathlib import Path
import numpy as np
from oct_search import evaluate

def params(V):
    B=V[1,0];W=V/B
    dx,dy=W[3,:2];v=W[2,1]/dy;u=W[2,0]-v*dx;r=1-u-v
    return np.array([dx,math.log(dy),math.log(u/r),math.log(v/r),
                     W[4,0],W[4,1]/dy,math.log(W[4,2]/dy),
                     W[5,0],W[5,1]/dy,math.log(-W[5,2]/dy)])
def vertices(p):
    dx,ldy,lu,lv,tx,ty,lh,bx,by,lk=p
    dy=math.exp(np.clip(ldy,-8,3));w=np.exp(np.array([0,lu,lv])-max(0,lu,lv));w/=w.sum()
    u,v=w[1:]
    return 35*np.array([[0,0,0],[1,0,0],[u+v*dx,v*dy,0],[dx,dy,0],
                       [tx,ty*dy,dy*math.exp(np.clip(lh,-12,5))],
                       [bx,by*dy,-dy*math.exp(np.clip(lk,-12,5))]])

rng=np.random.default_rng(917366)
start=time.time()
initial=np.array(json.loads((Path(__file__).resolve().parents[3]/'data/edge/discovery/oct_search_result.json').read_text())['best']['vertices'])
pool=[params(initial)];best=384;records=[]
scales=np.array([.3,.7,.7,.7,.2,.2,.8,.2,.2,.8])
for n in range(6000):
    p=pool[int(rng.integers(len(pool)))].copy()
    size=10**rng.uniform(-1.5,.4)
    mask=rng.random(10)<rng.uniform(.1,1)
    p+=size*scales*rng.normal(size=10)*mask
    V=vertices(p);score=evaluate(V)
    if score[0]<best:
        best=score[0];pool=[p]
        records.append({'iteration':n,'valid_tree_count':best,'vertices':V.tolist(),'parameters':p.tolist()})
        print(json.dumps(records[-1]),flush=True)
    elif score[0]==best and rng.random()<.3:
        pool.append(p)
        if len(pool)>40:pool.pop(0)
    if best==0:break
report={'status':'floating-point discovery only','seed':917366,'sample_count':n+1,
        'tree_count':384,'best':records[-1],'records':records,'runtime_seconds':time.time()-start}
(Path(__file__).resolve().parents[3]/'data/edge/discovery/oct_hill_result.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items()if k!='records'}),flush=True)
