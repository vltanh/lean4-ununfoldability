"""Exact seven-vertex, eight-face edge-ununfoldability certificate.

The verifier uses standard-library integers and Fractions only. It checks two
convex pyramids glued along a triangular facet, exact lower angle bounds in
multiples of pi/12, the seven necessary local cut clauses, all 585 dual trees,
and all 8192 original-edge cut subsets. No trigonometric approximation, Lean
invocation, optimizer, compiler, or external graph package is involved.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import argparse
import hashlib
import json

from convex_faced_eight_certificate import (
    sub, dot, cross, determinant, edges_and_owners, connected, acyclic, tree,
    matrix_tree_count, three_plane_vertex, inside, corner_cosine_data,
)

if not __debug__:
    raise RuntimeError("Run this verifier without Python optimization flags.")

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / "data/edge/convex_faced_seven_vertex_certificate.json"
VERTICES = [
    [9, 4, -1], [-7, 4, -1], [-1, -8, 1], [5, 16, 1],
    [0, 0, 0], [1, 0, 0], [1, 4, 0],
]
FACES = [
    [0, 1, 4, 5], [2, 3, 6, 4], [2, 3, 5], [2, 4, 5],
    [3, 5, 6], [0, 5, 6], [0, 1, 6], [1, 4, 6],
]
BASE = [4, 5, 6]
# Each cap is a convex quadrilateral pyramid with one triangular face removed.
# Half-spaces are n . x <= b; the final plane is their shared triangular facet.
LOWER_PLANES = [
    ([0, -1, -4], 0, 0), ([1, 0, 8], 1, 5),
    ([0, 1, 0], 4, 6), ([-4, 1, 32], 0, 7),
    ([0, 0, 1], 0, None),
]
UPPER_PLANES = [
    ([-4, 1, 4], 0, 1), ([4, -1, 0], 4, 2),
    ([0, -1, -8], 0, 3), ([1, 0, -4], 1, 4),
    ([0, 0, -1], 0, None),
]
# (face, vertex, lower bound numerator over 12, strict inequality).
ANGLE_BOUNDS = [
    (0, 4, 9, True), (0, 5, 10, True),
    (1, 4, 11, True), (1, 6, 11, True),
    (2, 5, 11, True),
    (3, 4, 6, True), (3, 5, 5, True),
    (4, 5, 0, True), (4, 6, 10, True),
    (5, 5, 4, True), (5, 6, 6, False),
    (6, 6, 11, True),
    (7, 4, 4, True), (7, 6, 5, True),
]
# The face chains are cyclically consecutive at the indicated central vertex.
# All their internal hinges retained would give a connected sector > 2*pi.
SECTORS = [
    (4, [0, 7, 1]),  # cut14 or cut46
    (6, [1, 7, 6]),  # cut46 or cut16
    (4, [0, 3, 1]),  # cut45 or cut24
    (5, [0, 3, 2]),  # cut45 or cut25
    (5, [0, 5, 4, 2]),  # cut05 or cut56 or cut35
    (6, [1, 4, 5]),  # cut36 or cut56
    (6, [4, 5, 6]),  # cut56 or cut06
]


def verify_cap(vertices, faces, planes, weights, expected, interior_point):
    assert len(weights) == len(planes) and all(w > 0 for w in weights)
    assert tuple(sum(w * plane[0][k] for w, plane in zip(weights, planes))
                 for k in range(3)) == (0, 0, 0)
    assert any(determinant(a[0], b[0], c[0]) != 0
               for a, b, c in combinations(planes, 3))
    # The positive relation and spanning normals rule out recession directions.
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
    return found


def verify_geometry(vertices, faces, edges, owners):
    assert vertices == VERTICES and faces == FACES
    assert len(vertices) == 7 and len(edges) == 13 and len(faces) == 8
    assert len(set(map(tuple, vertices))) == 7
    assert determinant(sub(vertices[0], vertices[4]),
                       sub(vertices[5], vertices[4]),
                       sub(vertices[6], vertices[4])) != 0
    normals = []
    for face in faces:
        normal = cross(sub(vertices[face[1]], vertices[face[0]]),
                       sub(vertices[face[2]], vertices[face[0]]))
        assert dot(normal, normal) > 0
        assert all(dot(normal, sub(vertices[v], vertices[face[0]])) == 0
                   for v in face)
        for a, b in zip(face, face[1:] + face[:1]):
            for c in face:
                if c not in (a, b):
                    assert dot(cross(sub(vertices[b], vertices[a]),
                                     sub(vertices[c], vertices[a])), normal) > 0
        normals.append(normal)
    for a, b in owners:
        cross_normal = cross(normals[a], normals[b])
        assert dot(cross_normal, cross_normal) > 0
    for k in range(3):
        for removed in combinations(range(7), k):
            assert connected(7, edges, removed)
    lower = verify_cap(vertices, faces, LOWER_PLANES, [17, 4, 16, 1, 4],
                       {0, 1, 4, 5, 6}, (Q(4, 5), Q(12, 5), Q(-2, 5)))
    upper = verify_cap(vertices, faces, UPPER_PLANES, [7, 6, 1, 4, 4],
                       {2, 3, 4, 5, 6}, (Q(6, 5), Q(12, 5), Q(2, 5)))
    assert lower & upper == {tuple(vertices[v]) for v in BASE}
    assert LOWER_PLANES[-1] == ([0, 0, 1], 0, None)
    assert UPPER_PLANES[-1] == ([0, 0, -1], 0, None)
    # At z=0 the lower cap gives y>=0, x<=1, y<=4, y<=4*x.
    # The upper cap gives y<=4*x, 4*x-y<=4, y>=0, x<=1.
    # In both, the redundant fourth inequality leaves exactly triangle456.
    assert [(n[:2], b) for n, b, _ in LOWER_PLANES[:-1]] == [
        ([0, -1], 0), ([1, 0], 1), ([0, 1], 4), ([-4, 1], 0)]
    assert [(n[:2], b) for n, b, _ in UPPER_PLANES[:-1]] == [
        ([-4, 1], 0), ([4, -1], 4), ([0, -1], 0), ([1, 0], 1)]
    # Thus two full-dimensional convex balls meet exactly along this facet.
    # Their union is a ball with the eight listed convex exterior faces.
    center = (Q(2, 3), Q(4, 3), Q(0))
    assert inside(LOWER_PLANES, center) and inside(UPPER_PLANES, center)
    radius = Q(1, 32)
    for dx, dy in product((-radius, radius), repeat=2):
        for dz in (-radius, Q(0)):
            assert inside(LOWER_PLANES, (center[0] + dx, center[1] + dy, dz))
        for dz in (Q(0), radius):
            assert inside(UPPER_PLANES, (center[0] + dx, center[1] + dy, dz))
    # Convexity fills these two half-boxes; the center is interior to the union.
    # Both convex caps contain it, so every segment from it stays in the union.
    return {"vertices": 7, "edges": 13, "faces": 8,
            "strictly_convex_faces": 8, "coplanar_adjacent_pairs": 0,
            "embedded_ball": "two convex quadrilateral pyramids glued along triangle456",
            "interior_star_center": ["2/3", "4/3", "0"]}


def verify_lower_angle(d, n, twelfths, strict):
    # d/sqrt(n) is the cosine of an interior angle in (0,pi).
    assert n > 0 and d * d < n
    if not strict:
        assert twelfths == 6 and d == 0
    elif twelfths == 0:
        pass  # Strict convexity already gives a positive corner angle.
    elif twelfths == 4:
        assert d >= 0 and 4 * d * d < n  # cos(pi/3)=1/2
    elif twelfths == 5:
        # cos(5*pi/12)^2=(2-sqrt(3))/4.
        assert d >= 0 and 2 * n - 4 * d * d > 0
        assert (2 * n - 4 * d * d) ** 2 > 3 * n * n
    elif twelfths == 6:
        assert d < 0  # angle > pi/2
    elif twelfths == 9:
        assert d < 0 and 2 * d * d > n  # cos(3*pi/4)=-sqrt(2)/2
    elif twelfths == 10:
        assert d < 0 and 4 * d * d > 3 * n  # cos(5*pi/6)=-sqrt(3)/2
    elif twelfths == 11:
        # cos(11*pi/12)^2=(2+sqrt(3))/4.
        assert d < 0 and 4 * d * d - 2 * n > 0
        assert (4 * d * d - 2 * n) ** 2 > 3 * n * n
    else:
        raise AssertionError("Unsupported exact angle comparison")


def angle_rows(vertices, faces):
    rows = []
    for f, v, lower, strict in ANGLE_BOUNDS:
        d, n = corner_cosine_data(vertices, faces[f], v)
        verify_lower_angle(d, n, lower, strict)
        rows.append({"face": f, "vertex": v, "dot": d,
                     "squared_norm_product": n,
                     "lower_bound_pi_twelfths": lower, "strict": strict})
    return rows


def local_clauses(faces, edges, owners):
    edge_index = {e: i for i, e in enumerate(edges)}
    bounds = {(f, v): (b, strict) for f, v, b, strict in ANGLE_BOUNDS}
    clauses = []
    for v, face_chain in SECTORS:
        assert len(face_chain) == len(set(face_chain))
        assert all(v in faces[f] for f in face_chain)
        assert sum(bounds[f, v][0] for f in face_chain) >= 24
        assert any(bounds[f, v][1] for f in face_chain)
        hinges = []
        for a, b in zip(face_chain, face_chain[1:]):
            common = tuple(sorted(set(faces[a]) & set(faces[b])))
            assert len(common) == 2 and v in common
            hinge = edge_index[common]
            assert set(owners[hinge]) == {a, b}
            hinges.append(hinge)
        # Consecutive hinges in a middle face are its two sides at v.
        for j, f in enumerate(face_chain[1:-1], 1):
            i = faces[f].index(v)
            sides = {tuple(sorted((v, faces[f][i - 1]))),
                     tuple(sorted((v, faces[f][(i + 1) % len(faces[f])]))) }
            assert {edges[hinges[j - 1]], edges[hinges[j]]} == sides
        clauses.append({"central_vertex": v, "face_chain": face_chain,
                        "cut_at_least_one": hinges,
                        "sector_lower_bound_pi_twelfths": sum(bounds[f, v][0]
                                                                for f in face_chain)})
    return clauses


def forced_cut_cycle(cut_edges):
    cut = set(cut_edges)
    def has(a, b):
        return tuple(sorted((a, b))) in cut
    p45 = [4, 5] if has(4, 5) else [4, 2, 5]
    p46 = [4, 6] if has(4, 6) else [4, 1, 6]
    if has(5, 6):
        p56 = [5, 6]
    elif has(0, 5):
        p56 = [5, 0, 6]
    else:
        p56 = [5, 3, 6]
    cycle = p45 + p56[1:] + p46[-2::-1]
    assert cycle[0] == cycle[-1]
    assert len(set(cycle[:-1])) == len(cycle) - 1
    assert len(cycle) >= 4
    assert all(has(a, b) for a, b in zip(cycle, cycle[1:]))
    return cycle


def make_tree_rows(edges, owners, clauses):
    rows = []
    for cut in combinations(range(13), 6):
        if not tree(7, [edges[i] for i in cut]):
            continue
        assert tree(8, [owners[i] for i in range(13) if i not in cut])
        witness = next(i for i, clause in enumerate(clauses)
                       if not set(clause["cut_at_least_one"]) & set(cut))
        rows.append({"cut_edges": list(cut), "violated_clause": witness})
    assert len(rows) == 585
    return rows


def verify_combinatorics(edges, owners, clauses, rows):
    primal = {tuple(cut) for cut in combinations(range(13), 6)
              if tree(7, [edges[i] for i in cut])}
    dual = {tuple(kept) for kept in combinations(range(13), 7)
            if tree(8, [owners[i] for i in kept])}
    assert len(primal) == len(dual) == 585
    assert matrix_tree_count(7, edges) == matrix_tree_count(8, owners) == 585
    assert len(rows) == 585
    listed = set()
    for row in rows:
        cut = tuple(row["cut_edges"])
        assert cut in primal and cut not in listed
        listed.add(cut)
        witness = row["violated_clause"]
        assert type(witness) is int and 0 <= witness < len(clauses)
        assert all(i not in cut for i in clauses[witness]["cut_at_least_one"])
    assert listed == primal
    assert {tuple(i for i in range(13) if i not in cut) for cut in listed} == dual
    satisfying = connected_kept = 0
    cycle_lengths = {}
    for mask in range(1 << 13):
        cut = [i for i in range(13) if mask >> i & 1]
        kept = [i for i in range(13) if not (mask >> i & 1)]
        all_clauses = all(any(mask >> i & 1 for i in c["cut_at_least_one"])
                          for c in clauses)
        is_connected = connected(8, [owners[i] for i in kept])
        connected_kept += is_connected
        if all_clauses:
            satisfying += 1
            cycle = forced_cut_cycle([edges[i] for i in cut])
            cycle_lengths[len(cycle) - 1] = cycle_lengths.get(len(cycle) - 1, 0) + 1
            assert not acyclic(7, [edges[i] for i in cut])
            assert not is_connected
    return {"primal_spanning_trees": len(primal), "dual_spanning_trees": len(dual),
            "local_cut_clauses": len(clauses), "all_cut_subsets_checked": 1 << 13,
            "clause_satisfying_cut_subsets": satisfying,
            "edge_connected_retained_subsets": connected_kept,
            "clause_satisfying_connected_retained_subsets": 0,
            "forced_simple_cut_cycle_lengths": cycle_lengths}


def make_certificate():
    edges, owners = edges_and_owners(FACES)
    clauses = local_clauses(FACES, edges, owners)
    return {"format": "convex-faced-seven-vertex-local-sector-certificate-v1",
            "arithmetic": "integers and exact rational numbers only",
            "vertices": VERTICES, "faces": FACES,
            "edges": [list(e) for e in edges],
            "dual_edges": [list(e) for e in owners],
            "angle_bounds": angle_rows(VERTICES, FACES),
            "local_clauses": clauses,
            "trees": make_tree_rows(edges, owners, clauses)}


def verify(certificate):
    assert certificate["format"] == "convex-faced-seven-vertex-local-sector-certificate-v1"
    vertices, faces = certificate["vertices"], certificate["faces"]
    edges, owners = edges_and_owners(faces)
    assert certificate["edges"] == [list(e) for e in edges]
    assert certificate["dual_edges"] == [list(e) for e in owners]
    geometry = verify_geometry(vertices, faces, edges, owners)
    angles = angle_rows(vertices, faces)
    assert certificate["angle_bounds"] == angles
    clauses = local_clauses(faces, edges, owners)
    assert certificate["local_clauses"] == clauses
    combinatorics = verify_combinatorics(edges, owners, clauses, certificate["trees"])
    return {"geometry": geometry,
            "angle_certificate": "fourteen integer cosine comparisons; seven sectors strictly above 2*pi",
            "combinatorics": combinatorics,
            "arithmetic": "exact integers and fractions; no floating point",
            "scope": "(7,13,8) star-shaped convex-faced edge-ununfoldability upper bound",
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
        report = verify(json.loads(DATA.read_text()))
    report["certificate_sha256"] = hashlib.sha256(DATA.read_bytes()).hexdigest()
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
