"""Optional exact check of the ten-vertex, seven-face construction.

The geometric and all-rotation proofs are in the Markdown/LaTeX notes.
This program is not a trusted premise and uses only the Python standard library.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


points = {"P": (10, 10, 10)}
for i in range(3):
    points[f"X{i}"] = tuple(0 if j == i else -5 for j in range(3))
    points[f"Y{i}"] = tuple(-2 if j == i else 0 for j in range(3))
    points[f"C{i}"] = tuple(-11 if j == i else 0 for j in range(3))

faces = {"T": ["C0", "C1", "C2"]}
planes = {"T": ((1, 1, 1), -11)}
for i in range(3):
    j, k = (i + 1) % 3, (i + 2) % 3
    faces[f"Q{i}"] = ["P", f"X{j}", f"Y{i}", f"X{k}"]
    planes[f"Q{i}"] = (tuple(5 if t == i else -3 for t in range(3)), -10)
    faces[f"R{i}"] = [f"C{j}", f"C{k}", f"Y{k}", f"X{i}", f"Y{j}"]
    planes[f"R{i}"] = (tuple(int(t == i) for t in range(3)), 0)

edge_counts = Counter()
face_edges = {}
for name, cycle in faces.items():
    normal, offset = planes[name]
    assert all(dot(normal, points[v]) == offset for v in cycle)
    fe = {
        frozenset((v, cycle[(i + 1) % len(cycle)]))
        for i, v in enumerate(cycle)
    }
    assert len(fe) == len(cycle)
    face_edges[name] = fe
    edge_counts.update(fe)

assert len(points) == 10 and len(edge_counts) == 15 and len(faces) == 7
assert set(edge_counts.values()) == {2}
assert all(sum(v in e for e in edge_counts) == 3 for v in points)
for f, g in combinations(faces, 2):
    shared = set(faces[f]) & set(faces[g])
    assert not shared or (
        len(shared) == 2 and frozenset(shared) in face_edges[f] & face_edges[g]
    )

# Exact acute-angle comparison at X0.
v = sub(points["Y1"], points["X0"])
w = sub(points["Y2"], points["X0"])
p = sub(points["P"], points["X0"])
assert dot(v, w) > 0 and dot(v, p) > 0
notch_cos_sq = Fraction(dot(v, w) ** 2, dot(v, v) * dot(w, w))
quad_cos_sq = Fraction(dot(v, p) ** 2, dot(v, v) * dot(p, p))
assert notch_cos_sq == Fraction(15, 17) ** 2
assert quad_cos_sq == Fraction(12**2, 187)
assert notch_cos_sq - quad_cos_sq == Fraction(27, 3179)

# Exact rational comparisons used to prove alpha < 3 eta at Y0.
assert Fraction(25, 43) < Fraction(16, 25)
assert Fraction(4, 5) < Fraction(47, 52)

print("EXACT_SEVEN_FACE_PASS: V=10 E=15 F=7; all planes and incidences")
print("EXACT_HINGE_CONSTANTS_PASS: positive angular gap and alpha < 3 eta")
