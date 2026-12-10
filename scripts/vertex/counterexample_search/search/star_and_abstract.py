"""Modest nonconvex frustum and adversarial quad-support batches."""
from fractions import Fraction as Q
from pathlib import Path
import json, random
from focused_search import exact_support_graphs, euler_transversal, pair

HERE=Path(__file__).resolve().parent


def star_frustum(radius, scale, height, translate=(0,0)):
    polygon=[(radius,0),(1,1),(0,radius),(-1,1),(-radius,0),(-1,-1),(0,-radius),(1,-1)]
    n=len(polygon);tx,ty=translate
    points=[(Q(x),Q(y),Q(0)) for x,y in polygon]
    points += [(scale*x+tx,scale*y+ty,Q(height)) for x,y in polygon]
    points += [(Q(0),Q(0),Q(0)),(Q(tx),Q(ty),Q(height))]
    faces=[[i,(i+1)%n,n+(i+1)%n,n+i] for i in range(n)]
    faces += [[2*n,(i+1)%n,i] for i in range(n)]
    faces += [[2*n+1,n+i,n+(i+1)%n] for i in range(n)]
    return points,faces


def serialize(points):return [[str(x) for x in p] for p in points]


def run_stars():
    out=[]
    for radius in (5,50,1000):
        for scale in (Q(1,100),Q(1,2),Q(2),Q(100)):
            for tx,ty in [(0,0),(13,-7)]:
                points,faces=star_frustum(radius,scale,1,(tx,ty))
                supports=exact_support_graphs(points,faces)
                result=euler_transversal(len(points),faces,supports,seconds=3)
                out.append({"kind":"nonconvex_star_frustum","radius":radius,"scale":str(scale),
                            "translation":[tx,ty],"vertices":serialize(points),"faces":faces,
                            "supports":supports,**result})
                (HERE/'star_frustum_results.json').write_text(json.dumps(out,indent=2)+'\n')
                print('star',radius,str(scale),(tx,ty),result['status'],result['seconds'],flush=True)
                if result['status']=='solver_infeasible':return


def run_abstract():
    data=json.loads((HERE/'projective_zonohedra_results.json').read_text())
    candidates=[r for i,r in enumerate(data) if i in (0,12,24)]
    rng=random.Random(736281)
    out=[]
    for example in candidates:
        faces=example['faces'];nv=len(example['source_vertices'])
        for repetition in range(20):
            pivots=[];supports=[]
            for f in faces:
                # A full generic convex quad graph: both diagonals plus the
                # two boundary edges at its universal corner.
                p=rng.randrange(4)
                pivots.append(p)
                supports.append(sorted({pair(f[0],f[2]),pair(f[1],f[3]),
                                        pair(f[p],f[(p+1)%4]),pair(f[p],f[(p-1)%4])}))
            result=euler_transversal(nv,faces,supports,seconds=3)
            out.append({"kind":"abstract_quad_models_no_metric_claim","faces":faces,"vertices":nv,
                        "pivots":pivots,"supports":supports,**result})
            (HERE/'abstract_quad_results.json').write_text(json.dumps(out,indent=2)+'\n')
            print('abstract',len(faces),repetition,result['status'],result['seconds'],flush=True)
            if result['status']=='solver_infeasible':return


if __name__=='__main__':
    run_stars();run_abstract()
