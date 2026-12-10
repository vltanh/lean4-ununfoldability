"""Exact eight-face obstruction certificate; standard-library arithmetic only.

All geometry checks use integers or Fractions. The local angle test is the
exact cosine comparison recorded in the accompanying proof note, not a
floating-point trigonometric computation. All 1,176 dual spanning trees are
covered, and every one of the 2^14 cut sets is checked against the eight
necessary local cut clauses. No Lean, compiler, optimizer, or external graph
package is invoked by this verifier.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import argparse
import hashlib
import json

if not __debug__:
    raise RuntimeError("Run this verifier without Python optimization flags.")

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / "data/edge/convex_faced_eight_certificate.json"

VERTICES = [
    [-4, -1, 0], [0, 1, -4], [0, 1, 4], [4, -1, 0],
    [-1, 0, 1], [-1, 0, -1], [1, 0, 1], [1, 0, -1],
]
FACES = [
    [0, 4, 5], [1, 2, 6, 7], [3, 6, 7], [0, 3, 6, 4],
    [0, 3, 7, 5], [1, 5, 7], [1, 2, 4, 5], [2, 4, 6],
]
CENTRAL_CYCLE = [4, 5, 7, 6]
# Each entry is (triangle face, its tip, the two central endpoints).
TRIANGLES = [(0, 0, 4, 5), (5, 1, 5, 7), (2, 3, 7, 6), (7, 2, 6, 4)]
BASE = [4, 6, 7, 5]
# Half-spaces n . x <= b. A cap has its four original faces plus the base.
LOWER_PLANES = [
    ([-1, 3, 0], 1, 0), ([1, 3, 0], 1, 2),
    ([0, -1, 1], 1, 3), ([0, -1, -1], 1, 4),
    ([0, 1, 0], 0, None),
]
UPPER_PLANES = [
    ([1, 1, 0], 1, 1), ([0, -3, -1], 1, 5),
    ([-1, 1, 0], 1, 6), ([0, -3, 1], 1, 7),
    ([0, -1, 0], 0, None),
]


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1],
            a[2] * b[0] - a[0] * b[2],
            a[0] * b[1] - a[1] * b[0])


def determinant(a, b, c):
    return dot(a, cross(b, c))


def square_distance(a, b):
    d = sub(a, b)
    return dot(d, d)


def edges_and_owners(faces):
    owners = {}
    for i, face in enumerate(faces):
        assert len(face) in (3, 4) and len(set(face)) == len(face)
        for a, b in zip(face, face[1:] + face[:1]):
            owners.setdefault(tuple(sorted((a, b))), []).append(i)
    assert all(len(fs) == 2 and fs[0] != fs[1] for fs in owners.values())
    edges = sorted(owners)
    return edges, [tuple(owners[e]) for e in edges]


def connected(n, edges, removed=()):
    allowed = set(range(n)) - set(removed)
    if not allowed:
        return True
    adjacent = {v: [] for v in allowed}
    for a, b in edges:
        if a in allowed and b in allowed:
            adjacent[a].append(b)
            adjacent[b].append(a)
    todo = [min(allowed)]
    seen = set(todo)
    for a in todo:
        for b in adjacent[a]:
            if b not in seen:
                seen.add(b)
                todo.append(b)
    return seen == allowed


def acyclic(n, edges):
    parent = list(range(n))

    def find(v):
        while parent[v] != v:
            v = parent[v]
        return v

    for a, b in edges:
        a, b = find(a), find(b)
        if a == b:
            return False
        parent[a] = b
    return True


def tree(n, edges):
    return len(edges) == n - 1 and acyclic(n, edges) and connected(n, edges)


def matrix_tree_count(n, edges):
    matrix = [[Q(0) for _ in range(n - 1)] for _ in range(n - 1)]
    for a, b in edges:
        if a < n - 1:
            matrix[a][a] += 1
        if b < n - 1:
            matrix[b][b] += 1
        if a < n - 1 and b < n - 1:
            matrix[a][b] -= 1
            matrix[b][a] -= 1
    result = Q(1)
    for i in range(n - 1):
        j = next(j for j in range(i, n - 1) if matrix[j][i])
        if i != j:
            matrix[i], matrix[j] = matrix[j], matrix[i]
            result = -result
        pivot = matrix[i][i]
        result *= pivot
        for j in range(i + 1, n - 1):
            factor = matrix[j][i] / pivot
            for k in range(i, n - 1):
                matrix[j][k] -= factor * matrix[i][k]
    assert result.denominator == 1
    return result.numerator


def three_plane_vertex(first, second, third):
    normals = [first[0], second[0], third[0]]
    rhs = [first[1], second[1], third[1]]
    denominator = determinant(*normals)
    if denominator == 0:
        return None
    coordinates = []
    for k in range(3):
        replaced = [list(row) for row in normals]
        for i in range(3):
            replaced[i][k] = rhs[i]
        coordinates.append(Q(determinant(*replaced), denominator))
    return tuple(coordinates)


def inside(planes, point, strict=False):
    return all(dot(normal, point) < bound if strict else
               dot(normal, point) <= bound for normal, bound, _ in planes)


def verify_cap(vertices, faces, planes, weights, expected, interior_point):
    # Positive dependence of spanning outward normals proves boundedness:
    # a recession direction has nonpositive dot product with each normal;
    # their positive combination is zero, so all dot products must be zero.
    assert all(w > 0 for w in weights)
    assert tuple(sum(w * plane[0][k] for w, plane in zip(weights, planes))
                 for k in range(3)) == (0, 0, 0)
    assert any(determinant(a[0], b[0], c[0]) != 0
               for a, b, c in combinations(planes, 3))
    assert inside(planes, interior_point, strict=True)
    found = set()
    for triple in combinations(planes, 3):
        p = three_plane_vertex(*triple)
        if p is not None and inside(planes, p):
            found.add(p)
    assert found == {tuple(vertices[v]) for v in expected}
    for normal, bound, face_id in planes:
        on_plane = {v for v in expected if dot(normal, vertices[v]) == bound}
        assert on_plane == set(BASE if face_id is None else faces[face_id])
        assert all(dot(normal, vertices[v]) <= bound for v in expected)
    return found


def verify_geometry(vertices, faces, edges, owners):
    assert vertices == VERTICES and faces == FACES
    assert len(vertices) == 8 and len(faces) == 8 and len(edges) == 14
    assert len(set(map(tuple, vertices))) == 8
    assert determinant(sub(vertices[1], vertices[0]),
                       sub(vertices[2], vertices[0]),
                       sub(vertices[4], vertices[0])) != 0
    normals = []
    for face in faces:
        normal = cross(sub(vertices[face[1]], vertices[face[0]]),
                       sub(vertices[face[2]], vertices[face[0]]))
        assert dot(normal, normal) > 0
        assert all(dot(normal, sub(vertices[v], vertices[face[0]])) == 0
                   for v in face)
        # Every other corner lies strictly on the same side of every edge.
        # This certifies a simple, positive-area, strictly convex polygon.
        for a, b in zip(face, face[1:] + face[:1]):
            for c in face:
                if c not in (a, b):
                    assert dot(cross(sub(vertices[b], vertices[a]),
                                     sub(vertices[c], vertices[a])), normal) > 0
        normals.append(normal)
    for a, b in owners:
        assert dot(cross(normals[a], normals[b]), cross(normals[a], normals[b])) > 0
    for k in range(3):
        for removed in combinations(range(8), k):
            assert connected(8, edges, removed)
    lower = verify_cap(vertices, faces, LOWER_PLANES, [1, 1, 4, 4, 2],
                       {0, 3, 4, 5, 6, 7}, (Q(0), Q(-1, 2), Q(0)))
    upper = verify_cap(vertices, faces, UPPER_PLANES, [4, 1, 4, 1, 2],
                       {1, 2, 4, 5, 6, 7}, (Q(0), Q(1, 2), Q(0)))
    assert lower & upper == {tuple(vertices[v]) for v in BASE}
    assert {tuple(vertices[v]) for v in BASE} == {
        (x, 0, z) for x, z in product((-1, 1), repeat=2)}
    # The cap inequalities place the caps in opposite closed half-spaces.
    # Their cross-section y=0 is exactly this square; their common facet is
    # therefore their entire intersection. Gluing the convex 3-balls along
    # that facet gives an embedded ball, with the eight listed exterior faces.
    assert LOWER_PLANES[-1] == ([0, 1, 0], 0, None)
    assert UPPER_PLANES[-1] == ([0, -1, 0], 0, None)
    assert {tuple(n[k] for k in (0, 2)) for n, b, f in LOWER_PLANES[:-1]} == {
        (-1, 0), (1, 0), (0, -1), (0, 1)}
    assert {tuple(n[k] for k in (0, 2)) for n, b, f in UPPER_PLANES[:-1]} == {
        (-1, 0), (1, 0), (0, -1), (0, 1)}
    # The origin is a star center: both convex caps contain it. The cube
    # [-1/4,1/4]^3 lies in their union, so it is an interior star center.
    assert inside(LOWER_PLANES, (0, 0, 0)) and inside(UPPER_PLANES, (0, 0, 0))
    for x, z in product((Q(-1, 4), Q(1, 4)), repeat=2):
        for y in (Q(-1, 4), Q(0)):
            assert inside(LOWER_PLANES, (x, y, z))
        for y in (Q(0), Q(1, 4)):
            assert inside(UPPER_PLANES, (x, y, z))
    assert all(dot(n, (0, 0, 0)) < b
               for n, b, face in LOWER_PLANES + UPPER_PLANES if face is not None)
    return {"vertices": 8, "edges": 14, "faces": 8,
            "strictly_convex_faces": 8, "coplanar_adjacent_pairs": 0,
            "embedded_ball": "two full-dimensional convex caps glued along one square facet",
            "interior_star_center": [0, 0, 0]}


def corner_cosine_data(vertices, face, vertex):
    i = face.index(vertex)
    a = sub(vertices[face[i - 1]], vertices[vertex])
    b = sub(vertices[face[(i + 1) % len(face)]], vertices[vertex])
    return dot(a, b), dot(a, a) * dot(b, b)


def verify_angles(vertices, faces):
    triangle_corners = quad_corners = 0
    for face in faces:
        for v in face:
            if v not in CENTRAL_CYCLE:
                continue
            numerator, squared_denominator = corner_cosine_data(vertices, face, v)
            if len(face) == 3:
                assert numerator == 2 and squared_denominator == 44
                # cos(beta)>0 and cos(beta)^2=1/11<1/4, so beta>pi/3.
                assert numerator > 0 and 4 * numerator**2 < squared_denominator
                triangle_corners += 1
            else:
                assert numerator == -6 and squared_denominator == 44
                # cos(q)<0 and cos(q)^2=9/11>3/4, so q>5*pi/6.
                assert numerator < 0 and 4 * numerator**2 > 3 * squared_denominator
                quad_corners += 1
    assert triangle_corners == quad_corners == 8
    # The connected three-face sector consists of two quads and one triangle:
    # q + beta + q > (5/6 + 1/3 + 5/6) pi = 2 pi.
    assert Q(5, 6) + Q(1, 3) + Q(5, 6) == 2
    return {"triangle_base_cosine_squared": "1/11", "triangle_base_angle_gt": "pi/3",
            "quadrilateral_central_cosine_squared": "9/11",
            "quadrilateral_central_cosine_sign": "negative",
            "quadrilateral_central_angle_gt": "5*pi/6",
            "three_face_sector_angle_gt": "2*pi"}


def local_clauses(faces, edges, owners):
    index = {e: i for i, e in enumerate(edges)}
    clauses = []
    for face, tip, u, v in TRIANGLES:
        assert set(faces[face]) == {tip, u, v}
        central = index[tuple(sorted((u, v)))]
        for endpoint in (u, v):
            spoke = index[tuple(sorted((tip, endpoint)))]
            central_other = next(f for f in owners[central] if f != face)
            spoke_other = next(f for f in owners[spoke] if f != face)
            assert central_other != spoke_other
            assert all(len(faces[f]) == 4 and endpoint in faces[f]
                       for f in (central_other, spoke_other))
            clauses.append({"triangle": face, "central_vertex": endpoint,
                            "cut_at_least_one": [central, spoke],
                            "three_faces": [central_other, face, spoke_other]})
    assert len(clauses) == 8
    return clauses


def make_tree_rows(edges, owners, clauses):
    rows = []
    for cut in combinations(range(len(edges)), 7):
        if not tree(8, [edges[i] for i in cut]):
            continue
        kept = set(range(len(edges))) - set(cut)
        assert tree(8, [owners[i] for i in kept])
        witness = next(i for i, clause in enumerate(clauses)
                       if not set(clause["cut_at_least_one"]) & set(cut))
        rows.append({"cut_edges": list(cut), "violated_clause": witness})
    assert len(rows) == 1176
    return rows


def verify_combinatorics(edges, owners, clauses, rows):
    primal_trees = {tuple(cut) for cut in combinations(range(14), 7)
                    if tree(8, [edges[i] for i in cut])}
    dual_trees = {tuple(kept) for kept in combinations(range(14), 7)
                  if tree(8, [owners[i] for i in kept])}
    assert len(primal_trees) == len(dual_trees) == 1176
    assert matrix_tree_count(8, edges) == matrix_tree_count(8, owners) == 1176
    assert len(rows) == 1176
    listed = set()
    for row in rows:
        cut = tuple(row["cut_edges"])
        assert cut in primal_trees and cut not in listed
        listed.add(cut)
        kept = tuple(i for i in range(14) if i not in cut)
        assert kept in dual_trees
        witness = row["violated_clause"]
        assert type(witness) is int and 0 <= witness < 8
        assert all(i not in cut for i in clauses[witness]["cut_at_least_one"])
    assert listed == primal_trees
    assert {tuple(i for i in range(14) if i not in cut) for cut in listed} == dual_trees
    # Independently check the short cut-cycle obstruction for every cut set,
    # including those not having seven edges.
    satisfy = connected_kept = 0
    for mask in range(1 << 14):
        cut = [i for i in range(14) if mask >> i & 1]
        kept = [i for i in range(14) if not (mask >> i & 1)]
        all_clauses = all(any(mask >> i & 1 for i in c["cut_at_least_one"])
                          for c in clauses)
        is_connected = connected(8, [owners[i] for i in kept])
        connected_kept += is_connected
        if all_clauses:
            satisfy += 1
            assert not acyclic(8, [edges[i] for i in cut])
            assert not is_connected
    assert satisfy == 2500
    return {"primal_spanning_trees": len(primal_trees),
            "dual_spanning_trees": len(dual_trees), "local_cut_clauses": 8,
            "all_cut_subsets_checked": 1 << 14,
            "clause_satisfying_cut_subsets": satisfy,
            "edge_connected_retained_subsets": connected_kept,
            "clause_satisfying_connected_retained_subsets": 0}


def make_certificate():
    edges, owners = edges_and_owners(FACES)
    clauses = local_clauses(FACES, edges, owners)
    return {"format": "convex-faced-eight-local-sector-certificate-v1",
            "arithmetic": "integers and exact rational numbers only",
            "vertices": VERTICES, "faces": FACES,
            "edges": [list(e) for e in edges],
            "dual_edges": [list(e) for e in owners],
            "central_cycle": CENTRAL_CYCLE,
            "local_clauses": clauses,
            "trees": make_tree_rows(edges, owners, clauses)}


def verify(certificate):
    assert certificate["format"] == "convex-faced-eight-local-sector-certificate-v1"
    vertices, faces = certificate["vertices"], certificate["faces"]
    edges, owners = edges_and_owners(faces)
    assert certificate["edges"] == [list(e) for e in edges]
    assert certificate["dual_edges"] == [list(e) for e in owners]
    assert certificate["central_cycle"] == CENTRAL_CYCLE
    geometry = verify_geometry(vertices, faces, edges, owners)
    angles = verify_angles(vertices, faces)
    clauses = local_clauses(faces, edges, owners)
    assert certificate["local_clauses"] == clauses
    combinatorics = verify_combinatorics(edges, owners, clauses, certificate["trees"])
    return {"geometry": geometry, "angle_certificate": angles,
            "combinatorics": combinatorics,
            "arithmetic": "exact integers and fractions; no floating point",
            "scope": "eight-face star-shaped convex-faced edge-ununfoldability upper bound",
            "Lean_status": "no Lean invocation or kernel verification"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the exact certificate")
    args = parser.parse_args()
    if args.write:
        certificate = make_certificate()
        report = verify(certificate)
        DATA.parent.mkdir(parents=True, exist_ok=True)
        DATA.write_text(json.dumps(certificate, indent=2) + "\n")
    else:
        certificate = json.loads(DATA.read_text())
        report = verify(certificate)
    report["certificate_sha256"] = hashlib.sha256(DATA.read_bytes()).hexdigest()
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
