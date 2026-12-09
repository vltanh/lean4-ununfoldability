"""Strict common-interior-point certificates for every edge net.

This supplements the independent interval development in
pyramid_exact_certificate.py. A rational point lying strictly to the left
of all six oriented triangle edges proves positive-area intersection.
Only integer arithmetic and fractions.Fraction are used.
"""
from fractions import Fraction as F
from pathlib import Path
from itertools import combinations
import json
import pyramid_exact_certificate as m

def mid(p):return tuple((x[0]+x[1])/2 for x in p)
def cross(u,v):return u[0]*v[1]-u[1]*v[0]
def sub(u,v):return tuple(a-b for a,b in zip(u,v))
def det(a,b,c):return cross(sub(b,a),sub(c,a))
def clipping(p,q):
    p=list(p)
    for i in range(3):
        a,b=q[i],q[(i+1)%3]
        out=[]
        if not p:return []
        for k,u in enumerate(p):
            v=p[(k+1)%len(p)]
            du,dv=det(a,b,u),det(a,b,v)
            if du>=0:out.append(u)
            if (du<0<dv) or (dv<0<du):
                t=du/(du-dv)
                out.append(tuple(x+t*(y-x) for x,y in zip(u,v)))
        p=out
    return p

def point_witness(p,q):
    poly=clipping(list(map(mid,p)),list(map(mid,q)))
    if len(poly)<3:return None
    center=[sum(v[k] for v in poly)/len(poly) for k in range(2)]
    # Keep the certificate coordinates short. This rounded rational is itself
    # the witness, with no rounding-error assumptions in its validation.
    den=1000
    x=tuple(F(round(c*den),den) for c in center)
    X=tuple(m.I(c) for c in x)
    bounds=[m.orient(t[i],t[(i+1)%3],X)[0] for t in (p,q) for i in range(3)]
    if min(bounds)<=0:return None
    return x,F(min(bounds).numerator*1000000//min(bounds).denominator,1000000)

def build_certificate():
    cert=[]
    for i,t in enumerate(m.TREES):
        tris=m.unfold(t)
        for a,b in combinations(range(6),2):
            if (a,b)==(0,1):continue
            w=point_witness(tris[a],tris[b])
            if w:
                x,bound=w
                cert.append({'tree_index':i,'hinges':t,'triangles':(a,b),
                             'common_point':[str(c) for c in x],
                             'strict_orientation_lower_bound':str(bound)})
                break
        else:
            raise AssertionError(('Missing point certificate',i,t))
    return cert

def verify_certificate(cert):
    assert len(cert)==len(m.TREES)==45
    for i,c in enumerate(cert):
        assert c['tree_index']==i
        assert tuple(map(tuple,c['hinges']))==m.TREES[i]
        tris=m.unfold(m.TREES[i])
        a,b=c['triangles']
        assert 0<=a<b<6 and (a,b)!=(0,1)
        X=tuple(m.I(F(v)) for v in c['common_point'])
        bound=F(c['strict_orientation_lower_bound'])
        assert bound>0
        for tr in (tris[a],tris[b]):
            for k in range(3):
                assert m.orient(tr[k],tr[(k+1)%3],X)[0]>=bound
    return True

if __name__=='__main__':
    cert=build_certificate()
    assert verify_certificate(cert)
    out={'vertices':m.VERTICES,'faces':m.FACES,'interval_precision_bits':m.BITS,
         'triangle_names':['ABC','ACD','BAP','CBP','DCP','ADP'],
         'nets':cert}
    path=Path(__file__).resolve().parents[2] / 'data/edge/pyramid_5vertex_point_certificate.json'
    path.write_text(json.dumps(out,indent=2))
    # Validate the serialized form too.
    assert verify_certificate(json.loads(path.read_text())['nets'])
    print('VERIFIED_STRICT_COMMON_INTERIOR_POINTS',len(cert))
    print('MINIMUM_ORIENTATION_LOWER_BOUND',min(F(c['strict_orientation_lower_bound']) for c in cert))
    print('CERTIFICATE_BYTES',path.stat().st_size)
