#!/usr/bin/env python3
"""Exact replay of the CF004 fixed-UV counterexample, not a minimum theorem.

The mathematical proof is in docs/proof/edge/cf004-fixed-hinge-obstruction.md.
Only Fraction arithmetic and integer square roots are used. No tree search,
optimization, floating-point geometry, or Lean is used by this checker.
"""
from fractions import Fraction as F
from math import isqrt


class I:
    """Closed rational interval; all operations enclose their real results."""
    def __init__(self, lo, hi=None):
        self.lo = F(lo)
        self.hi = F(lo if hi is None else hi)
        assert self.lo <= self.hi

    def __add__(self, other):
        other = iv(other)
        return I(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + -iv(other)

    def __rsub__(self, other):
        return iv(other) + -self

    def __mul__(self, other):
        other = iv(other)
        ends = [a * b for a in (self.lo, self.hi)
                for b in (other.lo, other.hi)]
        return I(min(ends), max(ends))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = iv(other)
        assert other.lo > 0 or other.hi < 0
        return self * I(1 / other.hi, 1 / other.lo)


def iv(x):
    return x if isinstance(x, I) else I(x)


def root(n, digits=30):
    """Enclose sqrt(n), with an independently checked rational bound."""
    n = F(n)
    assert n > 0
    scale = 10 ** digits
    k = isqrt(n.numerator * scale * scale // n.denominator)
    assert F(k * k, scale * scale) <= n
    assert n < F((k + 1) ** 2, scale * scale)
    return I(F(k, scale), F(k + 1, scale))


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def mul(t, a):
    return tuple(t * x for x in a)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def turn(a):
    return (-a[1], a[0])


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1],
            a[2] * b[0] - a[0] * b[2],
            a[0] * b[1] - a[1] * b[0])


VERTICES = {
    'U': (0, 0, 0), 'V': (50, 0, 0), 'P': (500, 10, 0),
    'A': (600, -10, 5), 'B': (140, 1, 0), 'Q': (1250, -20, 10),
}


def check_realization():
    A, B, U, V, P, Q = (VERTICES[x] for x in 'ABUVPQ')
    assert P == sub(add(mul(9, U), mul(10, B)), mul(18, V))
    assert Q == sub(add(V, mul(2, A)), mul(2, U))
    assert 9 + 10 - 18 == 1 and 1 + 2 - 2 == 1
    assert 9 * 1 - 18 * 2 == -27
    volume6 = dot(sub(B, A), cross(sub(U, A), sub(V, A)))
    assert volume6 != 0
    return volume6


def determinants(poly, z):
    return [det(sub(b, a), sub(z, a))
            for a, b in zip(poly, poly[1:] + poly[:1])]


def fixed_hinge_obstruction():
    # These three printed intervals suffice for every overlap assertion.
    r, s, t = root(5, 3), root(34001, 3), root(50901, 3)
    assert (r.lo, r.hi) == (F(2236, 1000), F(2237, 1000))
    assert (s.lo, s.hi) == (F(184393, 1000), F(184394, 1000))
    assert (t.lo, t.hi) == (F(225612, 1000), F(225613, 1000))
    U = (I(0), I(0))
    V = (I(50), I(0))
    P = (I(500), I(10))
    A = (I(600), -5 * r)
    Q = (I(1250), -10 * r)
    S = [U, A, Q, V]
    a1 = ((959700 + 5 * s) / 1601,
          (19990 - 200 * s) / 1601)
    a0 = ((1499500 - 5 * t) / 2501,
          (29990 + 250 * t) / 2501)
    delta = sub(a0, P)
    b0 = sub(sub(P, mul(F(2388, 695), delta)),
             mul(3 * s / 695, turn(delta)))
    z = (I(480), I(F(-17, 2)))
    groups = {'A1 in S': determinants(S, a1),
              'z in S': determinants(S, z),
              'z in G0': determinants([P, b0, a0], z)}
    result = {}
    for name, values in groups.items():
        assert all(x.lo > 0 for x in values), (name, values)
        result[name] = [x.lo.numerator // x.lo.denominator for x in values]
    return result


def fan(apex, neighbors, k, l, start):
    """The six points and three faces in the ledger's normalized fan."""
    w = [sub(VERTICES[v], VERTICES[apex]) for v in neighbors]
    order = [(start + j) % 3 for j in range(4)]
    points = [(I(1), I(0))]
    for j, h in zip(order, order[1:]):
        a, b, c = dot(w[j], w[j]), dot(w[h], w[h]), dot(w[j], w[h])
        points.append(mul(F(1, a), add(mul(c, points[-1]),
                                      mul(root(a * b - c * c), turn(points[-1])))))
    quad = next(j for j in range(3) if order[j] == 0)
    points.append(add(mul(k, points[quad]), mul(l, points[quad + 1])))
    points.append((I(0), I(0)))
    faces = []
    for j in range(3):
        faces.append([5, j, 4, j + 1] if j == quad else [5, j, j + 1])
    return points, faces


def supported_successful_net():
    # Cut PB in the P star and QA in the Q star. Keep their common AU edge.
    p, _ = fan('P', 'UBA', F(9, 18), F(10, 18), 1)
    q, _ = fan('Q', 'VAB', F(1, 2), F(2, 2), 1)
    # The CCW patch boundary uses A->U on P and U->A on Q.
    result = {}
    for name, points, edge in [('P', p, (1, 2)), ('Q', q, (4, 3))]:
        u, v = (points[j] for j in edge)
        vals = [det(sub(v, u), sub(points[j], u))
                for j in range(6) if j not in edge]
        assert all(x.lo > 0 for x in vals), name
        result[name] = [x.lo.numerator * 10**9 // x.lo.denominator for x in vals]
    return result


def longer_edge_does_not_fix_a_fan():
    """Exact second fixture: AU is longer, but the fixed P cut PA fails."""
    U3, P3, B3 = (0, 0, 0), (20, 0, 0), (30, 1, 0)
    A3, V3, Q3 = (10, 0, 1), (28, 1, 0), (38, 1, 1)
    assert P3 == sub(add(U3, mul(10, B3)), mul(10, V3))
    assert Q3 == sub(add(V3, A3), U3)
    assert dot(sub(B3, A3), cross(sub(U3, A3), sub(V3, A3))) == 2
    assert dot(sub(A3, U3), sub(A3, U3)) == 101
    assert dot(sub(B3, V3), sub(B3, V3)) == 4
    s, t = root(201, 3), root(885, 3)
    U, A, P, B = (I(0), I(0)), (I(10), I(1)), (I(20), I(0)), (I(30), I(-1))
    ag = ((1020 + s) / 101, (100 + 10 * s) / 101)
    vs = ((2800 - t) / 101, (280 + 10 * t) / 101)
    qs = add(A, vs)
    z = (I(12), I(2))
    result = {}
    for name, poly in [('z in S', [U, A, qs, vs]), ('z in G', [P, B, ag])]:
        vals = determinants(poly, z)
        assert all(x.lo > 0 for x in vals)
        result[name] = [x.lo.numerator * 1000 // x.lo.denominator for x in vals]
    return result


def longer_edge_nine_net_obstruction():
    """Both possible G copies overlap S, despite AU being longer than BV."""
    U3, P3, B3 = (0, 0, 0), (20, 0, 0), (30, 1, 0)
    A3, V3, Q3 = (10, 0, F(1, 100)), (28, 1, 0), (38, 1, F(1, 100))
    assert P3 == sub(add(U3, mul(10, B3)), mul(10, V3))
    assert Q3 == sub(add(V3, A3), U3)
    assert dot(sub(B3, A3), cross(sub(U3, A3), sub(V3, A3))) == F(1, 50)
    assert dot(sub(A3, U3), sub(A3, U3)) == F(1000001, 10000)
    assert dot(sub(B3, V3), sub(B3, V3)) == 4
    s, t = root(1000101, 3), root(1000785, 3)
    assert (s.lo, s.hi) == (F(1000050, 1000), F(1000051, 1000))
    assert (t.lo, t.hi) == (F(1000392, 1000), F(1000393, 1000))
    U, A = (I(0), I(0)), (I(10), I(F(1, 100)))
    P, B = (I(20), I(0)), (I(30), I(-1))
    ar = ((102000 + s) / 10100, (1000 + s) / 1010)
    bd = ((30000020 + s) / 1000001, (-10000 + 1000 * s) / 1000001)
    vs = ((28000000 - t) / 1000001, (28000 + 1000 * t) / 1000001)
    S = [U, A, add(A, vs), vs]
    zd, zr = (I(12), I(F(1, 10))), (I(19), I(F(1, 2)))
    groups = [
        ('zD in S', S, zd, [880, 463, 9123, 9540]),
        ('zD in Gdirect', [P, bd, A], zd, [8920, 159, 920]),
        ('zR in S', S, zr, [4810, 4463, 5193, 5539]),
        ('zR in Gremote', [P, B, ar], zr, [4000, 3079, 2920]),
    ]
    result = {}
    for name, poly, z, expected in groups:
        values = determinants(poly, z)
        assert all(x.lo > 0 for x in values), name
        bounds = [x.lo.numerator * 1000 // x.lo.denominator for x in values]
        assert bounds == expected
        result[name] = bounds
    return result


if __name__ == '__main__':
    print('six times signed core volume:', check_realization())
    print('strict determinant integer lower bounds:', fixed_hinge_obstruction())
    print('supported AU net; determinant lower bounds / 10^9:',
          supported_successful_net())
    print('longer-AU fixed-fan failure; determinant lower bounds / 1000:',
          longer_edge_does_not_fix_a_fan())
    print('longer-AU nine-net failure; determinant lower bounds / 1000:',
          longer_edge_nine_net_obstruction())
    print('PASS: exact fixed-hinge and longer-edge obstructions; no family closure.')
