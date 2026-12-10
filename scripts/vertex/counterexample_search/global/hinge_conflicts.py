"""Select a connected conflict-free set of original vertex hinges.

This is an obstruction-search RELAXATION, not an unfolding algorithm.
Every pair of faces sharing an original vertex contributes a candidate hinge,
including all pairs at a multiway source vertex. No noncrossing restriction is
imposed. Geometric validity of supplied conflict pairs is the caller's premise.
With transitive=True, selected equalities at each original vertex must be
equivalence classes. The full closed selection, not its extracted tree, is
the witness in this stronger mode.

SciPy/HiGHS MILP is used only for discovery. A feasible answer is replayed using
exact integer/set operations. An infeasible MILP status is NEVER a proof: export
the exact cut-clause CNF for a later proof-producing SAT solver and proof check.

Input JSON:
  {"faces": [["a","b","c"], ...],
   "conflicts": [[[face_i,face_j,"vertex"], [face_k,face_l,"vertex"]], ...]}

A hinge reference may instead be its zero-based index in the canonical hinge
list. A conflict may also be {"hinges": [ref, ref], "certificate": ...}; the
certificate is retained as metadata but is NOT geometrically checked here.

Example CLI:
  python hinge_conflicts.py input.json --output result.json --cnf exact.cnf

Public API:
  problem = build_problem(faces, conflicts)
  closed_problem = build_problem(faces, conflicts, transitive=True)
  result = solve_problem(problem, time_limit=30.0)
  write_cut_cnf(problem, path)
  verify_selection(problem, hinge_indices, require_tree=True)
"""

from __future__ import annotations

import argparse
from collections import deque
from dataclasses import dataclass, replace
from itertools import combinations
import json
from numbers import Integral
from pathlib import Path
from typing import Any, Iterable, Sequence


@dataclass(frozen=True)
class Hinge:
    a: int
    b: int
    vertex: int | str

    def triple(self) -> list[Any]:
        return [self.a, self.b, self.vertex]


@dataclass
class Problem:
    faces: tuple[tuple[int | str, ...], ...]
    hinges: tuple[Hinge, ...]
    conflicts: tuple[tuple[int, int], ...]
    conflict_metadata: tuple[dict[str, Any], ...]
    transitive: bool = False

    def exact_instance(self) -> dict[str, Any]:
        return {
            "format": "connected-hinge-conflicts-v1",
            "faces": [list(face) for face in self.faces],
            "hinges": [hinge.triple() for hinge in self.hinges],
            "conflict_indices": [list(pair) for pair in self.conflicts],
            "conflict_metadata": list(self.conflict_metadata),
            "geometric_conflicts_verified_by_this_program": False,
            "noncrossing_restrictions_imposed": False,
            "same_source_transitivity_required": self.transitive,
        }


def build_problem(
    faces: Sequence[Sequence[int | str]],
    conflicts: Iterable[Any] = (),
    *,
    transitive: bool = False,
) -> Problem:
    """Build all face-pair-plus-original-vertex hinges, deterministically."""
    if type(transitive) is not bool:
        raise ValueError("transitive must be a Boolean")
    clean_faces = tuple(tuple(face) for face in faces)
    if not clean_faces:
        raise ValueError("At least one face is required")
    for face in clean_faces:
        if not face or len(set(face)) != len(face):
            raise ValueError("Each original face needs a nonempty list of distinct labels")
        if any(type(v) not in (int, str) for v in face):
            raise ValueError("Original vertex labels must be integers or strings")

    face_sets = [set(face) for face in clean_faces]
    hinges = tuple(
        Hinge(a, b, vertex)
        for a, b in combinations(range(len(clean_faces)), 2)
        for vertex in clean_faces[a]
        if vertex in face_sets[b]
    )
    lookup = {(h.a, h.b, h.vertex): i for i, h in enumerate(hinges)}

    def resolve(reference: Any) -> int:
        if isinstance(reference, Integral) and not isinstance(reference, bool):
            index = int(reference)
            if not 0 <= index < len(hinges):
                raise ValueError(f"Hinge index outside the canonical list: {index}")
            return index
        if isinstance(reference, Hinge):
            a, b, vertex = reference.a, reference.b, reference.vertex
        else:
            if not isinstance(reference, (tuple, list)) or len(reference) != 3:
                raise ValueError(f"Expected hinge index or (face, face, vertex): {reference!r}")
            a, b, vertex = reference
        if type(a) is not int or type(b) is not int or a == b:
            raise ValueError(f"Invalid face indices in hinge reference: {reference!r}")
        key = (min(a, b), max(a, b), vertex)
        if key not in lookup:
            raise ValueError(f"Not an original common-vertex incidence: {reference!r}")
        return lookup[key]

    normalized: set[tuple[int, int]] = set()
    metadata: list[dict[str, Any]] = []
    for conflict in conflicts:
        if isinstance(conflict, dict):
            references = conflict.get("hinges")
            retained = {k: v for k, v in conflict.items() if k != "hinges"}
        else:
            references = conflict
            retained = {}
        if not isinstance(references, (tuple, list)) or len(references) != 2:
            raise ValueError("Every conflict must name exactly two hinges")
        i, j = sorted(resolve(reference) for reference in references)
        if i == j:
            raise ValueError("A two-hinge conflict must use two different candidate hinges")
        normalized.add((i, j))
        if retained:
            metadata.append({"hinge_indices": [i, j], **retained})
    return Problem(clean_faces, hinges, tuple(sorted(normalized)), tuple(metadata), transitive)


def same_source_closure(problem: Problem, selection: Iterable[int]) -> list[int]:
    """Exact equality closure, independently computed by disjoint-set unions.

    This does not invent equality across different original source vertices.
    The caller must provide valid unique hinge indices.
    """
    parents: dict[tuple[int | str, int], tuple[int | str, int]] = {}
    for h in problem.hinges:
        parents.setdefault((h.vertex, h.a), (h.vertex, h.a))
        parents.setdefault((h.vertex, h.b), (h.vertex, h.b))

    def root(key):
        while parents[key] != key:
            parents[key] = parents[parents[key]]
            key = parents[key]
        return key

    for i in selection:
        h = problem.hinges[i]
        a, b = root((h.vertex, h.a)), root((h.vertex, h.b))
        parents[a] = b
    return [i for i, h in enumerate(problem.hinges)
            if root((h.vertex, h.a)) == root((h.vertex, h.b))]


def iter_transitivity_clauses(problem: Problem):
    """For every source vertex and face triple, forbid exactly two equalities."""
    incident: dict[int | str, list[int]] = {}
    for fi, face in enumerate(problem.faces):
        for v in face:
            incident.setdefault(v, []).append(fi)
    lookup = {(h.a, h.b, h.vertex): i + 1 for i, h in enumerate(problem.hinges)}
    for v, faces in incident.items():
        for a, b, c in combinations(faces, 3):
            ab, ac, bc = lookup[a, b, v], lookup[a, c, v], lookup[b, c, v]
            yield (-ab, -ac, bc)
            yield (-ab, -bc, ac)
            yield (-ac, -bc, ab)


def verify_selection(
    problem: Problem,
    selection: Iterable[int],
    *,
    require_tree: bool = False,
) -> dict[str, Any]:
    """Exact verification; independent of MILP numbers, tolerances, or flows."""
    listed = tuple(selection)
    if any(type(i) is not int or not 0 <= i < len(problem.hinges) for i in listed):
        return {"valid": False, "reason": "invalid hinge index"}
    if len(set(listed)) != len(listed):
        return {"valid": False, "reason": "duplicate selected hinge"}
    selected = set(listed)
    for i, j in problem.conflicts:
        if i in selected and j in selected:
            return {"valid": False, "reason": "selected conflict", "conflict": [i, j]}
    if problem.transitive:
        missing = set(same_source_closure(problem, selected)) - selected
        if missing:
            return {"valid": False, "reason": "same-source equality closure missing",
                    "missing_hinge_indices": sorted(missing)}
    adjacent: list[list[tuple[int, int]]] = [[] for _ in problem.faces]
    for i in sorted(selected):
        hinge = problem.hinges[i]
        adjacent[hinge.a].append((hinge.b, i))
        adjacent[hinge.b].append((hinge.a, i))
    reached = {0}
    queue = deque([0])
    tree: list[int] = []
    while queue:
        a = queue.popleft()
        for b, i in adjacent[a]:
            if b not in reached:
                reached.add(b)
                queue.append(b)
                tree.append(i)
    if len(reached) != len(problem.faces):
        return {
            "valid": False,
            "reason": "disconnected selected graph",
            "root_component": sorted(reached),
        }
    if require_tree and len(selected) != len(problem.faces) - 1:
        return {"valid": False, "reason": "wrong tree edge count"}
    return {
        "valid": True,
        "connected": True,
        "conflict_free": True,
        "is_tree": len(selected) == len(problem.faces) - 1,
        "spanning_tree_indices": tree,
        "same_source_transitivity_required": problem.transitive,
        "same_source_transitivity_verified": problem.transitive,
    }


def solve_problem(problem: Problem, *, time_limit: float | None = 30.0,
                  transitive: bool | None = None) -> dict[str, Any]:
    """MILP discovery, then exact replay of the tree or full closed selection.

    Prefer setting transitive at build_problem, so CNF export and later replay
    retain the same semantics. This optional override is also supported.
    """
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, milp
    from scipy.sparse import coo_matrix

    if transitive is not None:
        if type(transitive) is not bool:
            raise ValueError("transitive must be a Boolean")
        problem = replace(problem, transitive=transitive)
    n, m = len(problem.faces), len(problem.hinges)
    output: dict[str, Any] = {
        "format": "connected-hinge-conflicts-result-v1",
        "face_count": n,
        "hinge_count": m,
        "conflict_count": len(problem.conflicts),
        "exact_instance": problem.exact_instance(),
        "infeasibility_proved": False,
        "geometric_unfolding_proved": False,
        "same_source_transitivity_required": problem.transitive,
    }

    def accept(selection: Iterable[int]) -> bool:
        chosen = sorted(selection)
        replay = verify_selection(problem, chosen)
        if not replay["valid"]:
            output["rounded_incumbent_replay"] = replay
            return False
        tree = replay["spanning_tree_indices"]
        tree_replay = verify_selection(replace(problem, transitive=False), tree, require_tree=True)
        if not tree_replay["valid"]:
            raise AssertionError("Exact auxiliary spanning-tree replay failed")
        if not problem.transitive:
            chosen, replay = tree, tree_replay
        output.update({
            "status": "exact_closed_relaxation_witness" if problem.transitive else "exact_relaxation_witness",
            "selected_indices": chosen,
            "selected_hinges": [problem.hinges[i].triple() for i in chosen],
            "tree_indices": tree,
            "tree_hinges": [problem.hinges[i].triple() for i in tree],
            "exact_replay": replay,
            "auxiliary_tree_replay": tree_replay,
            "auxiliary_tree_not_verified_for_transitivity": problem.transitive,
        })
        return True

    all_replay = verify_selection(problem, range(m))
    # Conflicts may make the all-hinge selection invalid, so incidence
    # connectivity is checked on a separate zero-conflict instance.
    bare = Problem(problem.faces, problem.hinges, (), ())
    incidence = verify_selection(bare, range(m))
    if not incidence["valid"]:
        output.update({
            "status": "incidence_graph_disconnected",
            "infeasibility_proved": True,
            "exact_disconnection_certificate": incidence["root_component"],
            "explanation": "No candidate hinge crosses the displayed root-component cut.",
        })
        return output
    if n == 1:
        assert accept([])
        output["solver_used"] = False
        return output
    if all_replay["valid"]:
        tree = all_replay["spanning_tree_indices"]
        chosen = same_source_closure(problem, tree) if problem.transitive else tree
        assert accept(chosen)
        output["solver_used"] = False
        return output

    # Variables: x_e (binary), forward flow y_e, reverse flow z_e.
    # The root sends n-1 units; each other face consumes one unit.
    rows: list[int] = []
    cols: list[int] = []
    vals: list[float] = []
    lower: list[float] = []
    upper: list[float] = []

    def row(coefficients: Iterable[tuple[int, float]], lo: float, hi: float) -> None:
        r = len(lower)
        for c, value in coefficients:
            rows.append(r)
            cols.append(c)
            vals.append(float(value))
        lower.append(float(lo))
        upper.append(float(hi))

    if not problem.transitive:
        row(((e, 1) for e in range(m)), n - 1, n - 1)
    balances: list[list[tuple[int, float]]] = [[] for _ in range(n)]
    for e, hinge in enumerate(problem.hinges):
        balances[hinge.a].extend(((m + e, -1), (2 * m + e, 1)))
        balances[hinge.b].extend(((m + e, 1), (2 * m + e, -1)))
        row(((m + e, 1), (e, -(n - 1))), -np.inf, 0)
        row(((2 * m + e, 1), (e, -(n - 1))), -np.inf, 0)
    for face, coefficients in enumerate(balances):
        balance = -(n - 1) if face == 0 else 1
        row(coefficients, balance, balance)
    for e, f in problem.conflicts:
        row(((e, 1), (f, 1)), -np.inf, 1)
    if problem.transitive:
        for neg_e, neg_f, pos_g in iter_transitivity_clauses(problem):
            row(((-neg_e-1, 1), (-neg_f-1, 1), (pos_g-1, -1)), -np.inf, 1)

    matrix = coo_matrix((vals, (rows, cols)), shape=(len(lower), 3 * m)).tocsc()
    integrality = np.zeros(3 * m, dtype=int)
    integrality[:m] = 1
    variable_upper = np.full(3 * m, n - 1, dtype=float)
    variable_upper[:m] = 1
    options: dict[str, Any] = {"presolve": True, "mip_rel_gap": 0.0}
    if time_limit is not None:
        options["time_limit"] = float(time_limit)
    result = milp(
        np.zeros(3 * m),
        integrality=integrality,
        bounds=Bounds(np.zeros(3 * m), variable_upper),
        constraints=LinearConstraint(matrix, np.asarray(lower), np.asarray(upper)),
        options=options,
    )
    output.update({"solver_used": True, "solver_status": int(result.status),
                   "solver_message": str(result.message)})
    if result.x is not None:
        rounded = [e for e in range(m) if result.x[e] >= 0.5]
        if accept(rounded):
            return output
    if result.status == 2:
        output.update({
            "status": "solver_reports_infeasible_unproved",
            "explanation": "Export the exact instance/CNF and obtain a separately checked UNSAT proof.",
        })
    else:
        output["status"] = "no_verified_witness"
    return output


def iter_cut_clauses(problem: Problem):
    """Exact CNF: conflicts, optional equality closure, and positive face cuts."""
    for e, f in problem.conflicts:
        yield (-(e + 1), -(f + 1))
    if problem.transitive:
        yield from iter_transitivity_clauses(problem)
    # The root face 0 is always outside the subset, avoiding duplicate cuts.
    for subset in range(1, 1 << (len(problem.faces) - 1)):
        face_mask = subset << 1
        yield tuple(
            e + 1 for e, hinge in enumerate(problem.hinges)
            if bool(face_mask & (1 << hinge.a)) != bool(face_mask & (1 << hinge.b))
        )


def write_cut_cnf(problem: Problem, path: str | Path, *, max_faces: int = 24) -> dict[str, int]:
    """Export the exact relaxation; no solver result is used in this export."""
    n = len(problem.faces)
    if n > max_faces:
        raise ValueError("Explicit cut CNF is exponential; use a compact reachability encoding at this size")
    count = len(problem.conflicts) + (1 << (n - 1)) - 1
    if problem.transitive:
        count += sum(1 for _ in iter_transitivity_clauses(problem))
    with Path(path).open("w") as out:
        out.write("c Original-vertex hinge connectivity with supplied geometric conflicts\n")
        out.write("c Geometric conflicts are a separate proof premise.\n")
        out.write(f"c Same-source transitivity required: {problem.transitive}\n")
        out.write(f"p cnf {len(problem.hinges)} {count}\n")
        for clause in iter_cut_clauses(problem):
            out.write(" ".join(map(str, clause)) + (" " if clause else "") + "0\n")
    return {"variables": len(problem.hinges), "clauses": count}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--cnf", type=Path)
    parser.add_argument("--time-limit", type=float, default=30.0)
    parser.add_argument("--transitive", action="store_true")
    args = parser.parse_args()
    source = json.loads(args.input.read_text())
    problem = build_problem(source["faces"], source.get("conflicts", source.get("conflict_indices", ())),
                            transitive=args.transitive or source.get("same_source_transitivity_required", source.get("transitive", False)))
    result = solve_problem(problem, time_limit=args.time_limit)
    if args.cnf:
        result["exact_cnf"] = {"path": str(args.cnf), **write_cut_cnf(problem, args.cnf)}
    formatted = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.output:
        args.output.write_text(formatted)
        print(json.dumps({k: result[k] for k in ("status", "face_count", "hinge_count", "conflict_count", "infeasibility_proved")}))
    else:
        print(formatted, end="")


if __name__ == "__main__":
    main()
