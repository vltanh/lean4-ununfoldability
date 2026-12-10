"""Exact obstruction to the two-supported-edges lemma for a four-face cap.

This is NOT an obstruction to edge unfolding. It checks that no edge layout
of the specified cap can be contained in a half-plane supported along AP
or BP. Every dual spanning tree is covered. All arithmetic is integer or
Fraction arithmetic with outward-rounded dyadic intervals; no floats occur.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt
from functools import lru_cache
from pathlib import Path
import argparse
import json

BITS = 80
SCALE = 1 << BITS
VERTICES = [(0, 0, 0), (4, 0, 0), (8, 12, 0), (-24, 1, 0), (0, 1, 1)]
VERTEX_NAMES = ['A', 'B', 'C', 'D', 'P']
FACES = [[0, 1, 2, 3], [4, 2, 1], [4, 3, 2], [4, 0, 3]]
FACE_NAMES = ['ABCD', 'PBC', 'PCD', 'PDA']
# The original internal hinges, with their two incident cap faces.
HINGES = [(0, 1, (1, 2)), (0, 2, (2, 3)), (0, 3, (0, 3)),
          (1, 2, (2, 4)), (2, 3, (3, 4))]
HINGE_NAMES = ['BC', 'CD', 'DA', 'CP', 'DP']
# Boundary edge, its unique incident face, and a point on the face-interior side.
BOUNDARIES = [('AP', 3, 0, 4, 3), ('BP', 1, 1, 4, 2)]
CERTIFICATE = Path(__file__).resolve().parents[2] / 'data/edge/four_face_cap_support_certificate.json'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def ceildiv(a, b):
    return -((-a) // b)


def interval(q):
    q = Q(q)
    return q.numerator * SCALE // q.denominator, ceildiv(q.numerator * SCALE, q.denominator)


def add(a, b): return a[0] + b[0], a[1] + b[1]
def neg(a): return -a[1], -a[0]
def sub(a, b): return add(a, neg(b))


def mul(a, b):
    values = [x * y for x in a for y in b]
    return min(values) // SCALE, ceildiv(max(values), SCALE)


def scale(a, q):
    q = Q(q)
    values = [x * q.numerator for x in a]
    return min(values) // q.denominator, ceildiv(max(values), q.denominator)


@lru_cache(None)
def sqrt_interval(q):
    q = Q(q)
    require(q > 0, 'A nondegenerate triangle requires a positive radicand.')
    lo = isqrt(q.numerator * SCALE * SCALE // q.denominator)
    hi = lo + 1
    require(lo * lo * q.denominator <= q.numerator * SCALE * SCALE,
            'Incorrect square-root lower endpoint.')
    require(q.numerator * SCALE * SCALE <= hi * hi * q.denominator,
            'Incorrect square-root upper endpoint.')
    return lo, hi


def point_add(a, b): return tuple(add(x, y) for x, y in zip(a, b))
def point_sub(a, b): return tuple(sub(x, y) for x, y in zip(a, b))
def point_scale(a, q): return tuple(scale(x, q) for x in a)
def point_mul(a, q): return tuple(mul(x, q) for x in a)
def quarter_turn(a): return neg(a[1]), a[0]
def determinant(a, b): return sub(mul(a[0], b[1]), mul(a[1], b[0]))
def orient(a, b, c): return determinant(point_sub(b, a), point_sub(c, a))


def strict_sign(a):
    require(a[0] > 0 or a[1] < 0, 'Orientation sign was not certified.')
    return 1 if a[0] > 0 else -1


def squared_distance(a, b):
    return sum((x - y) ** 2 for x, y in zip(VERTICES[a], VERTICES[b]))


@lru_cache(None)
def coefficients(a, b, c):
    length2 = squared_distance(a, b)
    alpha = Q(length2 + squared_distance(a, c) - squared_distance(b, c), 2 * length2)
    radicand = Q(squared_distance(a, c), length2) - alpha * alpha
    return alpha, sqrt_interval(radicand)


def develop_vertex(A, B, a, b, c, side):
    alpha, beta = coefficients(a, b, c)
    d = point_sub(B, A)
    return point_add(point_add(A, point_scale(d, alpha)),
                     point_scale(point_mul(quarter_turn(d), beta), side))


def spanning_trees():
    result = []
    for chosen in combinations(range(len(HINGES)), len(FACES) - 1):
        component = list(range(len(FACES)))
        def root(a):
            while component[a] != a:
                a = component[a]
            return a
        for i in chosen:
            a, b, _ = HINGES[i]
            a, b = root(a), root(b)
            if a == b:
                break
            component[a] = b
        else:
            require(len({root(a) for a in range(len(FACES))}) == 1, 'Disconnected tree.')
            result.append(chosen)
    require(len(result) == 8, 'Unexpected dual-tree count.')
    return result


def develop(chosen):
    # The quadrilateral is the root, rigidly placed in its original xy-plane.
    placed = {0: {v: (interval(VERTICES[v][0]), interval(VERTICES[v][1]))
                  for v in FACES[0]}}
    adjacency = [[] for _ in FACES]
    for i in chosen:
        f, g, edge = HINGES[i]
        adjacency[f].append((g, edge))
        adjacency[g].append((f, edge))
    queue = [0]
    for f in queue:
        for g, (a, b) in adjacency[f]:
            if g in placed:
                continue
            A, B = placed[f][a], placed[f][b]
            old = next(v for v in FACES[f] if v not in (a, b))
            side = -strict_sign(orient(A, B, placed[f][old]))
            placed[g] = {a: A, b: B}
            for c in FACES[g]:
                if c not in (a, b):
                    placed[g][c] = develop_vertex(A, B, a, b, c, side)
            queue.append(g)
    require(len(placed) == len(FACES), 'Incomplete development.')
    return placed


def verify_geometry():
    # All non-endpoint base vertices must be strictly left of every cyclic edge.
    for a, b in zip(FACES[0], FACES[0][1:] + FACES[0][:1]):
        ax, ay, az = VERTICES[a]
        bx, by, bz = VERTICES[b]
        require(az == bz == 0, 'Base is not horizontal.')
        for c in FACES[0]:
            if c in (a, b):
                continue
            cx, cy, cz = VERTICES[c]
            require(cz == 0 and (bx - ax) * (cy - ay) - (by - ay) * (cx - ax) > 0,
                    'Base quadrilateral is not strictly convex.')
    require(VERTICES[4][2] > 0, 'Apex is not above the base.')
    by_edge = {}
    for f, cycle in enumerate(FACES):
        for a, b in zip(cycle, cycle[1:] + cycle[:1]):
            by_edge.setdefault(tuple(sorted((a, b))), []).append(f)
    actual_internal = {(tuple(sorted(faces)), edge) for edge, faces in by_edge.items()
                       if len(faces) == 2}
    expected_internal = {(tuple(sorted((f, g))), tuple(sorted(edge))) for f, g, edge in HINGES}
    require(actual_internal == expected_internal, 'Internal hinge list is incomplete.')
    require({edge for edge, faces in by_edge.items() if len(faces) == 1}
            == {(0, 1), (0, 4), (1, 4)}, 'Incorrect cap boundary.')


def witness(placed, boundary):
    name, f, a, b, interior_vertex = boundary
    A, B = placed[f][a], placed[f][b]
    side = strict_sign(orient(A, B, placed[f][interior_vertex]))
    candidates = []
    for g, vertices in placed.items():
        for v, point in vertices.items():
            value = scale(orient(A, B, point), side)
            if value[1] < 0:
                candidates.append((-value[1], g, v))
    require(bool(candidates), 'No strict opposite-side witness for ' + name)
    gap, g, v = max(candidates)
    bound = gap // SCALE
    require(bound > 0, 'Determinant gap too small for the integer certificate.')
    return {'boundary': name, 'face': g, 'vertex': v, 'determinant_gap_at_least': bound}


def make_certificate():
    verify_geometry()
    return {'status': 'exact support restriction only; not an unfolding obstruction',
            'vertices': VERTICES, 'faces': FACES, 'interval_bits': BITS,
            'trees': [{'retained_hinges': list(t),
                       'witnesses': [witness(develop(t), boundary) for boundary in BOUNDARIES]}
                      for t in spanning_trees()]}


def verify_certificate(data):
    verify_geometry()
    require(data['vertices'] == [list(v) for v in VERTICES], 'Unexpected spatial vertices.')
    require(data['faces'] == FACES and data['interval_bits'] == BITS, 'Unexpected model.')
    trees = spanning_trees()
    require(len(data['trees']) == len(trees), 'Missing or extra tree certificate.')
    minimum = None
    for entry, tree in zip(data['trees'], trees):
        require(entry['retained_hinges'] == list(tree), 'Incorrect tree enumeration.')
        placed = develop(tree)
        require(len(entry['witnesses']) == len(BOUNDARIES), 'Missing boundary witness.')
        for item, boundary in zip(entry['witnesses'], BOUNDARIES):
            name, f, a, b, interior_vertex = boundary
            require(item['boundary'] == name, 'Incorrect boundary edge.')
            g, v, bound = item['face'], item['vertex'], item['determinant_gap_at_least']
            require(type(g) is int and g in placed and type(v) is int and v in placed[g],
                    'Invalid witness vertex copy.')
            require(type(bound) is int and bound > 0, 'Gap must be a positive integer.')
            A, B = placed[f][a], placed[f][b]
            side = strict_sign(orient(A, B, placed[f][interior_vertex]))
            value = scale(orient(A, B, placed[g][v]), side)
            require(value[1] <= -bound * SCALE, 'Opposite-side determinant gap failed.')
            minimum = bound if minimum is None else min(minimum, bound)
    return minimum


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='regenerate the exact certificate')
    args = parser.parse_args()
    if args.write:
        CERTIFICATE.write_text(json.dumps(make_certificate(), indent=2) + '\n')
    data = json.loads(CERTIFICATE.read_text())
    minimum = verify_certificate(data)
    print(f'PASS: 8 dual trees, 16 strict half-plane failures; determinant gap >= {minimum}.')
    print('The cap cannot be supported at AP or BP. Its ordinary edge unfoldability is not excluded.')


if __name__ == '__main__':
    main()
