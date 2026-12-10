"""Optional exact coordinate/incidence audit of the 12-vertex construction.

This checks the stated face data. Embeddedness and the complete vertex-hinging
obstruction are established by the pen-and-paper proof, not by this program.
"""
from itertools import combinations
from collections import Counter,defaultdict

vertices={}
for s in (-1,1):
    vertices[f'G{s}']=(0,48*s,8)
    vertices[f'K{s}']=(48*s,0,-8)
    for t in (-1,1):
        vertices[f'A{s},{t}']=(3*s,5*t,2)
        vertices[f'E{s},{t}']=(5*s,3*t,-2)
faces={}
planes={}
for s in (-1,1):
    faces[f'Q{s}']=['G1','G-1',f'E{s},-1',f'A{s},-1',f'A{s},1',f'E{s},1']
    planes[f'Q{s}']=(2*s,0,1,8)
    faces[f'S{s}']=[f'K{s}',f'A{s},1',f'A{s},-1']
    planes[f'S{s}']=(2*s,0,9,24)
for t in (-1,1):
    faces[f'R{t}']=['K-1','K1',f'A1,{t}',f'E1,{t}',f'E-1,{t}',f'A-1,{t}']
    planes[f'R{t}']=(0,-2*t,1,-8)
    faces[f'T{t}']=[f'G{t}',f'E1,{t}',f'E-1,{t}']
    planes[f'T{t}']=(0,-2*t,9,-24)

def det(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def proper_cross(a,b,c,d):
    return det(a,b,c)*det(a,b,d)<0 and det(c,d,a)*det(c,d,b)<0
def on_segment(p,a,b):
    return det(a,b,p)==0 and all(min(a[k],b[k])<=p[k]<=max(a[k],b[k]) for k in (0,1))
def segments_intersect(a,b,c,d):
    return (proper_cross(a,b,c,d) or on_segment(a,c,d) or on_segment(b,c,d)
            or on_segment(c,a,b) or on_segment(d,a,b))

edges=Counter();vertex_edges=defaultdict(set);face_edges={}
for name,cycle in faces.items():
    assert len(cycle)==len(set(cycle))
    a,b,c,d=planes[name]
    assert all(a*x+b*y+c*z==d for x,y,z in map(vertices.get,cycle))
    polygon=[vertices[v][:2] for v in cycle]
    n=len(polygon)
    assert all(det(polygon[i-1],polygon[i],polygon[(i+1)%n])!=0 for i in range(n))
    for i,j in combinations(range(n),2):
        if (i-j)%n in (1,n-1):continue
        assert not segments_intersect(polygon[i],polygon[(i+1)%n],polygon[j],polygon[(j+1)%n])
    fe=set()
    for i,u in enumerate(cycle):
        v=cycle[(i+1)%n];e=frozenset((u,v));edges[e]+=1;fe.add(e)
        vertex_edges[u].add(e);vertex_edges[v].add(e)
    face_edges[name]=fe
assert len(vertices)==12 and len(faces)==8 and len(edges)==18
assert set(edges.values())=={2}
assert all(len(es)==3 for es in vertex_edges.values())
for f,g in combinations(faces,2):
    shared=set(faces[f])&set(faces[g])
    assert len(shared) in (0,2),(f,g,shared)
    if shared:assert frozenset(shared) in face_edges[f]&face_edges[g]
hexes=[f for f in faces if len(faces[f])==6]
tris=[f for f in faces if len(faces[f])==3]
assert len(hexes)==len(tris)==4
assert all(face_edges[f]&face_edges[g] for f,g in combinations(hexes,2))
omitted=[]
for f in tris:
    nonneighbors=[g for g in hexes if not(face_edges[f]&face_edges[g])]
    assert len(nonneighbors)==1
    omitted+=nonneighbors
assert set(omitted)==set(hexes)

# Exact squared-cosine checks at the representative mixed vertex A++.
def diff(u,v):return tuple(a-b for a,b in zip(u,v))
def dot(u,v):return sum(a*b for a,b in zip(u,v))
A=vertices['A1,1'];B=vertices['A1,-1'];E=vertices['E1,1'];K=vertices['K1']
u=diff(B,A);v=diff(E,A);w=diff(K,A)
assert dot(u,v)>0 and 6*dot(u,v)**2==dot(u,u)*dot(v,v)
assert dot(u,w)>0 and 86*dot(u,w)**2==dot(u,u)*dot(w,w)
print('EXACT_VERTEX_GEOMETRY_PASS: V=12 E=18 F=8; planar simple faces; truncated-tetrahedron incidence')
print('EXACT_ANGLES_PASS: cos(notch)=1/sqrt(6), cos(triangle)=1/sqrt(86)')
