"""Exact algebraic verification of the three-face heterogeneous guard patch."""
import sympy as s

m=s.Rational(321,80)
M=s.Rational(399,40)
B=2*m+2
v=s.zeros(3,1)
a=s.Matrix([-B,0,0])
b=s.Matrix([-m,-1,0])
w=s.Matrix([s.Rational(798,401),s.Rational(321,8020),s.sqrt(2456959)/8020])

assert s.simplify(M*M+1-B*B)==0
assert s.simplify(w.dot(w)-4)==0
assert s.simplify(a.dot(w)+2*M)==0
assert s.simplify(b.dot(w)+2*m)==0
assert s.simplify(a.dot(a)-(M*M+1))==0
assert s.simplify(b.dot(b)-(m*m+1))==0
assert s.det(s.Matrix.hstack(a,b,w))>0

faces={
    'F':(m,[v,a,b+(2/B)*a,b]),
    'H':(m,[v,w,b+(m+1)*w,b]),
    'G':(M,[v,a,a+(M+1)*w,w]),
}
for name,(parameter,face) in faces.items():
    edges=[face[(i+1)%4]-face[i] for i in range(4)]
    lengths=[s.simplify(e.dot(e)) for e in edges]
    expected=[s.Integer(4),parameter*parameter+1,(2*parameter+2)**2,parameter*parameter+1]
    assert sorted(lengths)==sorted(expected)
    normal=edges[0].cross(edges[1])
    assert normal!=s.zeros(3,1)
    assert all(s.simplify(normal.dot(p-face[0]))==0 for p in face)
    turns=[s.simplify(normal.dot(edges[i].cross(edges[(i+1)%4]))) for i in range(4)]
    assert all(t>0 for t in turns)
    print(name,'strictly convex, planar, exact squared edge lengths:',lengths)

print('PASS: exact convex trihedral patch; all three guard parameters exceed 4.')
