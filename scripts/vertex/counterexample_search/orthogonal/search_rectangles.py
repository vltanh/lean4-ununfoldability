"""Bounded exact-geometry search of rectangle-faced orthogonal spheres.

Unit voxel boundaries certify embedding. Rectangle covers introduce original
faces, with every rectangle corner marked on all incident boundary segments.
No support-certificate failure or MILP failure is called ununfoldability.
"""
from collections import defaultdict, Counter
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import argparse, json, random, sys, time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'search'))
sys.path.insert(0, str(HERE.parent / 'global'))
sys.path.insert(0, str(HERE.parent))
import focused_search as fs
import hinge_conflicts as hc
import local_conflicts as lc


def point(axis, plane, x, y):
    p = [0, 0, 0]
    p[axis], p[(axis+1)%3], p[(axis+2)%3] = plane, x, y
    return tuple(p)


def rect_corners(key, rect):
    axis, plane, sign = key
    x0, y0, x1, y1 = rect
    out = [point(axis, plane, x0, y0), point(axis, plane, x1, y0),
           point(axis, plane, x1, y1), point(axis, plane, x0, y1)]
    return out if sign == 1 else list(reversed(out))


def boundary(voxels):
    planes = defaultdict(set)
    for p in voxels:
        for axis, sign in product(range(3), (-1, 1)):
            q = list(p); q[axis] += sign
            if tuple(q) in voxels:
                continue
            key = (axis, p[axis] + (sign == 1), sign)
            planes[key].add((p[(axis+1)%3], p[(axis+2)%3]))
    return planes


def connected(adj, banned=()):
    banned = set(banned)
    start = next((v for v in adj if v not in banned), None)
    if start is None:
        return True
    seen = {start}; todo = [start]
    while todo:
        a = todo.pop()
        for b in adj[a]:
            if b not in seen and b not in banned:
                seen.add(b); todo.append(b)
    return len(seen) + len(banned) == len(adj)


def manifold_sphere(cycles):
    edge_faces = defaultdict(list); links = defaultdict(lambda: defaultdict(list))
    for fi, f in enumerate(cycles):
        for i, v in enumerate(f):
            a, b = f[i-1], f[(i+1)%len(f)]
            links[v][a].append(b); links[v][b].append(a)
            edge_faces[tuple(sorted((v,b)))].append(fi)
    if not all(len(ii) == 2 for ii in edge_faces.values()):
        return False, 'boundary edge not incident to two faces'
    for v, link in links.items():
        if not all(len(aa) == 2 for aa in link.values()) or not connected(link):
            return False, 'vertex link is not one cycle'
    dual = {i: set() for i in range(len(cycles))}
    for a,b in edge_faces.values():
        dual[a].add(b); dual[b].add(a)
    if not connected(dual):
        return False, 'disconnected boundary'
    if len(links) - len(edge_faces) + len(cycles) != 2:
        return False, 'Euler characteristic is not two'
    return True, {'V': len(links), 'E': len(edge_faces), 'F': len(cycles)}


def rectangle_cover(cells, rng, style):
    remaining = set(cells); out = []
    while remaining:
        x, y = rng.choice(sorted(remaining))
        xmin, xmax = min(a for a,b in remaining), max(a for a,b in remaining)+1
        ymin, ymax = min(b for a,b in remaining), max(b for a,b in remaining)+1
        options = []
        for x0 in range(xmin,x+1):
            for x1 in range(x+1,xmax+1):
                for y0 in range(ymin,y+1):
                    for y1 in range(y+1,ymax+1):
                        if all((a,b) in remaining for a in range(x0,x1) for b in range(y0,y1)):
                            area=(x1-x0)*(y1-y0)
                            if style == 0: score=area+rng.random()*.5
                            elif style == 1: score=area*rng.uniform(.5,1.5)
                            else: score=max(x1-x0,y1-y0)+rng.random()*.8
                            options.append((score,(x0,y0,x1,y1)))
        _, chosen=max(options)
        out.append(chosen)
        x0,y0,x1,y1=chosen
        remaining.difference_update(product(range(x0,x1),range(y0,y1)))
    return out


def marked_complex(planes, rng, style):
    rectangles = [(key,rect) for key,cells in sorted(planes.items())
                  for rect in rectangle_cover(cells,rng,style)]
    corners = [rect_corners(key,rect) for key,rect in rectangles]
    points = sorted(set(v for f in corners for v in f))
    index = {p:i for i,p in enumerate(points)}
    faces = []
    for f in corners:
        marked = []
        for a,b in zip(f,f[1:]+f[:1]):
            axis = next(i for i in range(3) if a[i]!=b[i])
            lo,hi = sorted((a[axis],b[axis]))
            along = [p for p in points if all(p[j]==a[j] for j in range(3) if j!=axis)
                     and lo<=p[axis]<=hi]
            along.sort(key=lambda p:p[axis],reverse=a[axis]>b[axis])
            marked.extend(index[p] for p in along[:-1])
        faces.append(marked)
    return points,faces,rectangles


def proper_complex(faces):
    edges=[{tuple(sorted((a,b))) for a,b in zip(f,f[1:]+f[:1])} for f in faces]
    for i,j in combinations(range(len(faces)),2):
        common=set(faces[i])&set(faces[j])
        if len(common)>2:
            return False,'face pair shares more than one cell'
        if len(common)==2 and not(tuple(sorted(common)) in edges[i]&edges[j]):
            return False,'face pair shares two disconnected vertices'
    ok,stats=manifold_sphere(faces)
    if not ok:return ok,stats
    adj={v:set() for f in faces for v in f}
    for ee in edges:
        for a,b in ee:adj[a].add(b);adj[b].add(a)
    if min(map(len,adj.values()))<3:return False,'vertex degree below three'
    for deleted in combinations(adj,2):
        if not connected(adj,deleted):return False,'graph is not three-connected'
    stats['degree_counts']=dict(Counter(map(len,adj.values())))
    return True,stats


def exact_same_vertex_conflicts(points,faces):
    incident=defaultdict(list)
    for fi,f in enumerate(faces):
        for i,v in enumerate(f):
            a=fs.sub(points[f[i-1]],points[v]);b=fs.sub(points[f[(i+1)%len(f)]],points[v])
            d=fs.dot(a,b)
            assert d<=0
            units=2 if d<0 else 1  # exact multiples of 90 degrees
            incident[v].append((fi,units))
    out=[]
    for v,entries in incident.items():
        for triple in combinations(entries,3):
            if sum(angle for _,angle in triple)<=4:continue
            ids=[f for f,_ in triple]
            for i,middle in enumerate(ids):
                left,right=[f for f in ids if f!=middle]
                out.append({'hinges':[[middle,left,v],[middle,right,v]],
                            'certificate':{'type':'corner_angle_sum','vertex':v,
                                           'faces':ids,'quarter_turns':sum(a for _,a in triple)}})
    return out


def shapes():
    out=[]
    out.append(('l_prism',{(0,0,0),(1,0,0),(0,1,0)}))
    out.append(('notched_cube',set(product(range(2),repeat=3))-{(1,1,1)}))
    out.append(('six_armed', {(0,0,0)}|{tuple(sign if i==axis else 0 for i in range(3))
                                       for axis,sign in product(range(3),(-1,1))}))
    out.append(('three_step', {(x,y,z) for x,y in product(range(3),repeat=2) for z in range(3-x)}))
    out.append(('cross_height', {(x,y,z) for x,y in product(range(3),repeat=2)
                                for z in range(3 if x==1 or y==1 else 1)}))
    out.append(('saddle_terrain', {(x,y,z) for x,y in product(range(3),repeat=2)
                                  for z in range(3 if (x<1)==(y<1) else 1)}))
    out.append(('corner_dent',set(product(range(3),repeat=3))-{(2,2,2),(1,2,2),(2,1,2),(2,2,1)}))
    out.append(('two_dents',set(product(range(3),repeat=3))-{(0,0,2),(2,2,2),(0,0,1),(2,2,1)}))
    return out


def run(maximum=24,seconds=3):
    rng=random.Random(2026121009);report=[]
    for name,voxels in shapes():
        planes=boundary(voxels)
        unit=[rect_corners(k,(x,y,x+1,y+1)) for k,cells in planes.items() for x,y in cells]
        ok,reason=manifold_sphere(unit)
        if not ok:
            report.append({'shape':name,'status':'invalid_voxel_boundary','reason':reason})
            continue
        for style in range(3):
            points,faces,rectangles=marked_complex(planes,rng,style)
            ok,stats=proper_complex(faces)
            rec={'shape':name,'style':style,'voxels':sorted(voxels),'points':points,'faces':faces,
                 'rectangles':rectangles,'cell_complex_valid':ok,'validation':stats}
            if not ok:
                rec['status']='invalid_original_face_complex'
            else:
                supports=fs.exact_support_graphs(points,faces)
                witness=fs.euler_transversal(len(points),faces,supports,seconds=seconds)
                rec['supports']=supports;rec['support_result']=witness;rec['status']=witness['status']
                rec['marked_flat_corners']=sum(len(f)-4 for f in faces)
                rec['flat_face_count']=sum(len(f)>4 for f in faces)
                if witness['status']!='positive_exact_witness':
                    # Retry a timeout only; solver infeasibility remains an unproved report.
                    if witness['status']=='unresolved':
                        witness=fs.euler_transversal(len(points),faces,supports,seconds=15)
                        rec['support_result']=witness;rec['status']=witness['status']
                    if witness['status']!='positive_exact_witness':
                        pp={v:tuple(map(Q,p)) for v,p in enumerate(points)}
                        ff={i:f for i,f in enumerate(faces)}
                        conflicts=exact_same_vertex_conflicts(points,faces)
                        found,attempts=lc.discover(pp,ff,{i:set(map(frozenset,s)) for i,s in enumerate(supports)},limit=500)
                        for c in found:
                            conflicts.append({'hinges':[[c['middle'],c['left'],c['a']],
                                                        [c['middle'],c['right'],c['b']]],
                                              'certificate':{'type':'universal_point',**c}})
                        rec['conflicts']=conflicts;rec['local_attempts']=attempts
                        rec['hinge_result']=hc.solve_problem(hc.build_problem(faces,conflicts),time_limit=15)
            report.append(rec)
            (HERE/'results.json').write_text(json.dumps(report,indent=2)+'\n')
            print(name,style,stats,rec['status'],rec.get('marked_flat_corners'),flush=True)
            if len(report)>=maximum:return report
    return report


if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--maximum',type=int,default=24)
    parser.add_argument('--seconds',type=float,default=3)
    args=parser.parse_args()
    rr=run(args.maximum,args.seconds)
    print(dict(Counter(r['status'] for r in rr)),flush=True)
