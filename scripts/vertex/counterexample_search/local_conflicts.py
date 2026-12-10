"""Discover and EXACTLY certify forbidden pairs of vertex hinges.

The optimization only proposes a rational common-overlap point. Every
accepted conflict is replayed using rational dot/cross inequalities that
cover all rotations and reflections of both leaves. No negative numerical
optimization result has mathematical significance.
"""
from fractions import Fraction as Q
from itertools import combinations
import math


def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def cross(a,b): return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def scale(k,a): return tuple(k*x for x in a)
def add(a,b): return tuple(x+y for x,y in zip(a,b))


def normal(points,face):
    for j in range(1,len(face)-1):
        n=cross(sub(points[face[j]],points[face[0]]),sub(points[face[j+1]],points[face[0]]))
        if any(n): return n
    raise ValueError('zero area')


def corner(points,face,v):
    i=face.index(v)
    return sub(points[face[(i+1)%len(face)]],points[v]),sub(points[face[(i-1)%len(face)]],points[v])


def validate_polygon(points,face):
    """Reject nonexact, nonplanar, nonconvex, or degenerate inputs."""
    if len(face)<3 or len(set(face))!=len(face):return False
    coords=[points[v] for v in face]
    if any(len(p)!=3 or any(type(x) not in (int,Q) for x in p) for p in coords):return False
    if len(set(coords))!=len(coords):return False
    try:n=normal(points,face)
    except ValueError:return False
    if any(dot(n,sub(p,coords[0])) for p in coords):return False
    for a,b in zip(coords,coords[1:]+coords[:1]):
        edge=sub(b,a)
        if not any(edge):return False
        if any(dot(n,cross(edge,sub(p,a)))<0 for p in coords):return False
    return True








def sqrt_bounds(x,bits=90):
    """Exact enclosing rational interval, not floating-point rounding."""
    x=Q(x);den=x.denominator*(1<<bits)
    rad=x.numerator*x.denominator*(1<<(2*bits))
    lo=math.isqrt(rad)
    return Q(lo,den),Q(lo if lo*lo==rad else lo+1,den)


def quotient_bounds(n,rad):
    lo,hi=sqrt_bounds(rad)
    assert lo>0
    a,b=n/hi,n/lo
    return min(a,b),max(a,b)


def endpoint_dot_bounds(a,g,f,ng,nf,q,sign):
    """Dot product T(a).q, where T sends ray g to ray f.

    T preserves plane orientation for sign=1 and reverses it for sign=-1.
    No square root is approximated without a rigorous rational enclosure.
    """
    length=dot(g,g)*dot(f,f)
    first=dot(a,g)*dot(q,f)
    second=sign*dot(a,cross(ng,g))*dot(q,cross(nf,f))
    l0,h0=quotient_bounds(first,length)
    l1,h1=quotient_bounds(second,length*dot(ng,ng)*dot(nf,nf))
    return l0+l1,h0+h1


def certify_universal_leaf_point(points,middle,v,leaf,p):
    """Exact continuous-rotation kernel check, for corners at least 90 degrees.

    If true, p lies strictly inside every isometric placement of leaf
    hinged at v whose interior is disjoint from middle near the hinge.
    """
    mf,mw=corner(points,middle,v);gf,gw=corner(points,leaf,v)
    if dot(mf,mw)>0 or dot(gf,gw)>0:return False
    nf,ng=normal(points,middle),normal(points,leaf)
    q=sub(p,points[v])
    if dot(nf,q)!=0 or dot(q,q)==0:return False
    qp=cross(nf,q)
    zero_arc=(dot(mf,mw)**2==dot(mf,mf)*dot(mw,mw)
              and dot(gf,gw)**2==dot(gf,gf)*dot(gw,gw))
    for a_label,b_label in zip(leaf,leaf[1:]+leaf[:1]):
        edge=sub(points[b_label],points[a_label])
        a=cross(edge,ng)  # outward normal in the leaf plane
        b=dot(a,sub(points[a_label],points[v]))
        assert b>=0, 'Expected a convex cyclic leaf'
        for sign in (1,-1):
            # The positive rotation arc begins at the middle's last ray
            # and ends at its first ray. Its length is at most pi.
            g0,g1=(gf,gw) if sign==1 else (gw,gf)
            if endpoint_dot_bounds(a,g0,mw,ng,nf,q,sign)[1]>=b:return False
            if endpoint_dot_bounds(a,g1,mf,ng,nf,q,sign)[1]>=b:return False
            if zero_arc:continue  # a singleton arc has no interior maximum
            # The interior maximum is ||a|| ||q|| exactly when the ray q
            # lies in the swept normal arc. Either strict negative cross
            # product excludes it. Uncertain signs are handled conservatively.
            cross0=endpoint_dot_bounds(a,g0,mw,ng,nf,scale(-1,qp),sign)
            cross1=endpoint_dot_bounds(a,g1,mf,ng,nf,qp,sign)
            if cross0[1]<0 or cross1[1]<0:continue
            if not (b>0 and dot(a,a)*dot(q,q)<b*b):return False
    return True


def universal_certificate(points,faces,middle,a,g,b,h,p):
    if len({middle,g,h})!=3:return False
    if a not in faces[middle] or a not in faces[g]:return False
    if b not in faces[middle] or b not in faces[h]:return False
    if len(p)!=3 or any(type(x) not in (int,Q) for x in p):return False
    if not all(validate_polygon(points,faces[f]) for f in (middle,g,h)):return False
    return (certify_universal_leaf_point(points,faces[middle],a,faces[g],p)
            and certify_universal_leaf_point(points,faces[middle],b,faces[h],p))


def propose_universal_point(points,faces,middle,a,g,b,h,samples=16):
    """A finite LP only PROPOSES p; universal_certificate is decisive."""
    import numpy as np
    from scipy.optimize import linprog
    f=faces[middle];origin=points[f[0]];nf=normal(points,f)
    ex_exact=sub(points[f[1]],origin);ey_exact=cross(nf,ex_exact)
    ex=np.array(ex_exact,dtype=float);ex/=np.linalg.norm(ex)
    nn=np.array(nf,dtype=float);nn/=np.linalg.norm(nn)
    ey=np.cross(nn,ex)
    def flatten(p):
        q=np.array(sub(p,origin),dtype=float)
        return np.array([q@ex,q@ey])
    rows=[];rhs=[]
    for v,lf in ((a,g),(b,h)):
        leaf=faces[lf];mu,mw=corner(points,f,v);gu,gw=corner(points,leaf,v)
        if dot(mu,mw)>0 or dot(gu,gw)>0:return None
        ng=normal(points,leaf)
        alpha=math.acos(max(-1,min(1,float(dot(mu,mw))/math.sqrt(float(dot(mu,mu)*dot(mw,mw))))))
        beta=math.acos(max(-1,min(1,float(dot(gu,gw))/math.sqrt(float(dot(gu,gu)*dot(gw,gw))))))
        width=2*math.pi-alpha-beta
        mu2=np.array([float(np.dot(np.array(mu,dtype=float),ex)),float(np.dot(np.array(mu,dtype=float),ey))])
        phi=math.atan2(mu2[1],mu2[0])
        at=flatten(points[v])
        gu_norm=math.sqrt(float(dot(gu,gu)))
        gperp=cross(ng,gu);gperp_norm=math.sqrt(float(dot(gperp,gperp)))
        for la,lb in zip(leaf,leaf[1:]+leaf[:1]):
            outward=cross(sub(points[lb],points[la]),ng)
            size=math.sqrt(float(dot(outward,outward)))
            o2=np.array([float(dot(outward,gu))/gu_norm,float(dot(outward,gperp))/gperp_norm])/size
            offset=float(dot(outward,sub(points[la],points[v])))/size
            for sign in (1,-1):
                start=phi+alpha+(beta if sign==-1 else 0)
                local=o2*np.array([1,sign])
                for k in range(samples+1):
                    theta=start+width*k/samples
                    co,si=math.cos(theta),math.sin(theta)
                    out=np.array([co*local[0]-si*local[1],si*local[0]+co*local[1]])
                    rows.append([out[0],out[1],1]);rhs.append(offset+out@at)
    result=linprog([0,0,-1],A_ub=rows,b_ub=rhs,bounds=[(None,None)]*3,method='highs')
    if not result.success or result.x[2]<1e-7:return None
    off=result.x[0]*ex+result.x[1]*ey
    tx=float(np.dot(off,np.array(ex_exact,dtype=float))/float(dot(ex_exact,ex_exact)))
    ty=float(np.dot(off,np.array(ey_exact,dtype=float))/float(dot(ey_exact,ey_exact)))
    for den in (1000,100000,10000000):
        p=add(origin,add(scale(Q(tx).limit_denominator(den),ex_exact),scale(Q(ty).limit_denominator(den),ey_exact)))
        if universal_certificate(points,faces,middle,a,g,b,h,p):return p
    if samples<128:return propose_universal_point(points,faces,middle,a,g,b,h,4*samples)
    return None




def discover(points,faces,supports=None,limit=None):
    memberships={v:[f for f,vs in faces.items() if v in vs] for v in points}
    found=[];attempts=0
    for middle,vs in faces.items():
        for ia,a in enumerate(vs):
            for b in vs[ia:]:
                if a!=b and supports is not None and frozenset((a,b)) in supports[middle]:continue
                for g in memberships[a]:
                    if g==middle:continue
                    for h in memberships[b]:
                        if h in (middle,g):continue
                        if a==b and str(g)>str(h):continue
                        attempts+=1
                        p=propose_universal_point(points,faces,middle,a,g,b,h)
                        if p is not None:
                            found.append({'middle':middle,'a':a,'left':g,'b':b,'right':h,'point':list(map(str,p))})
                        if limit is not None and attempts>=limit:return found,attempts
    return found,attempts


def demo_trapezoids():
    # Abstract three-face hinge geometry for the proved local gadget.
    # Each leaf's unused corner labels are distinct, and only its chosen
    # narrow corner is identified. Input planar poses need not be embedded;
    # this fixture tests the local theorem, not a spherical realization.
    k=[(-1,0,0),(1,0,0),(5,1,0),(-5,1,0)]
    points={f'm{i}':tuple(map(Q,p)) for i,p in enumerate(k)}
    faces={'M':[f'm{i}' for i in range(4)]}
    for name,at in [('G','m0'),('H','m1')]:
        shift=sub(points[at],k[0]);cycle=[at]
        for j in range(1,4):
            label=f'{name}{j}';points[label]=add(k[j],shift);cycle.append(label)
        faces[name]=cycle
    p=(Q(0),Q(-2,3),Q(0))
    assert universal_certificate(points,faces,'M','m0','G','m1','H',p)
    found=propose_universal_point(points,faces,'M','m0','G','m1','H')
    assert found is not None
    return points,faces,p,found


def replay_uniform_polygon(record):
    """Replay all indicated middle ports against EVERY leaf corner.

    This verifies a local hinge gadget, not a three-dimensional sphere.
    It uses the standard library only; no LP or orientation sampling.
    """
    def exact(x):
        if type(x) not in (int,str):raise ValueError('Expected an exact rational')
        return Q(x)
    polygon=[tuple(map(exact,p)) for p in record['polygon']]
    total=0
    for witness in record['witnesses']:
        p=tuple(map(exact,witness['point']))
        for anchor in witness['middle_ports']:
            for leaf_port in range(len(polygon)):
                points={f'm{i}':v for i,v in enumerate(polygon)}
                middle=[f'm{i}' for i in range(len(polygon))]
                vertex=f'm{anchor}'
                shift=sub(points[vertex],polygon[leaf_port]);leaf=[]
                for i,q in enumerate(polygon):
                    label=vertex if i==leaf_port else f'g{i}'
                    points[label]=add(q,shift);leaf.append(label)
                if not (validate_polygon(points,middle) and validate_polygon(points,leaf)
                        and certify_universal_leaf_point(points,middle,vertex,leaf,p)):
                    raise ValueError(f'Failed exact containment: {anchor}, {leaf_port}')
                total+=1
    if total!=record['exact_leaf_checks']:raise ValueError('Wrong check count')
    return total


if __name__=='__main__':
    import argparse,json
    from pathlib import Path
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay',type=Path,help='Replay a local uniform-polygon JSON certificate exactly')
    args=parser.parse_args()
    if args.replay:
        count=replay_uniform_polygon(json.loads(args.replay.read_text()))
        print(f'PASS: {count} exact universal leaf containments; all rotations and both reflection classes.')
        print('This is a local hinge gadget, not a closed polyhedral counterexample.')
    else:
        _,_,p,found=demo_trapezoids()
        print('Exact local obstruction replay passed:',tuple(map(str,p)))
        print('Independent proposed rational witness:',tuple(map(str,found)))
