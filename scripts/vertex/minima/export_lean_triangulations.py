#!/usr/bin/env python3
"""Export normalized-star witnesses and their kernel replay as Lean source."""

import gzip
import json
import re
from collections import defaultdict
from pathlib import Path

from normalized_triangulations import SearchNode, normalized_search


ROOT = Path(__file__).resolve().parents[3]
SOURCE = ROOT / "data/vertex/minima/minima_normalized_triangulations.json.gz"
DEST = ROOT / "Ununfoldability/Vertex/Minima/TriangulationData"
MODULE_ROOT = "Ununfoldability.Vertex.Minima.TriangulationData"
# Limit kernel reduction to subtrees small enough to replay independently.
KERNEL_BATCH_SIZE = 200


def ls(items):
    return "[" + ", ".join(map(str, items)) + "]"


def complex_source(faces):
    return "{" + ", ".join("{" + ", ".join(map(str, t)) + "}" for t in faces) + "}"


def concat(names):
    """Right-nested concatenation, so that kernel reduction reaches every
    element through a single append per enclosing part."""
    return " ++ (\n  ".join(names) + ")" * (len(names) - 1)


def replay_shape(n, d, node, name, state):
    """Emit a search step and list the children requiring separate proofs."""
    if node.size <= KERNEL_BATCH_SIZE or node.boundary_edge is None:
        return ["  decide +kernel"], []
    u, v = node.boundary_edge
    kids = [w for w in range(n) if w in node.children]
    children = [(node.children[w], f"{name}_{w}", (w, u, v)) for w in kids]
    proof = "List.forall_mem_nil _"
    for _, child, _ in reversed(children):
        proof = f"List.forall_mem_cons.mpr ⟨{child}_checked,\n      {proof}⟩"
    tactics = [f"  exact checkLF_succ_of_kids (edge := ({u}, {v})) {ls(kids)} (by decide +kernel)",
               f"    ({proof})"]
    return tactics, children


def replay_theorem(n, d, theorem, fuel, state, tactics):
    return (f"theorem {theorem} :\n"
            f"    checkLF {n} {d} (fanL {d}) (acceptL targets witnessesL hints {n})\n"
            f"      {fuel} ({state}) = true := by\n" + "\n".join(tactics) + "\n\n")


def subtree_source(n, d, node, name, fuel, parent, triangle):
    tactics, children = replay_shape(n, d, node, name, name)
    w, u, v = triangle
    source = f"def {name} : List Tri := sort3 {w} {u} {v} :: {parent}\n\n"
    for child, child_name, child_triangle in children:
        source += subtree_source(n, d, child, child_name, fuel - 1, name, child_triangle)
    return source + replay_theorem(n, d, f"{name}_checked", fuel, name, tactics)


def root_theorem(n, d, fuel):
    """The finite-set search, obtained from the list replay of the root."""
    return (f"theorem search_checked :\n"
            f"    check {n} {d} (fan {d}) (accept targets witnesses {n}) {fuel} (fan {d}) = true := by\n"
            f"  have h := checkL_sound (accept := accept targets witnesses {n}) (by decide +kernel)\n"
            f"    (fun _ hl h => acceptL_sound hl h) {fuel} (fanL {d}) (by decide +kernel)\n"
            f"    search_checkedL\n"
            f"  rwa [decodeC_fanL] at h\n\n")


def link_failure(n, faces):
    """The first vertex whose link is empty or disconnected, with the
    neighbors reached from its least neighbor as a bit mask."""
    for v in range(n):
        link = defaultdict(set)
        for t in faces:
            if v in t:
                a, b = (x for x in t if x != v)
                link[a].add(b)
                link[b].add(a)
        if not link:
            return v, 0
        start = min(link)
        reached, todo = {start}, [start]
        while todo:
            u = todo.pop()
            for w in link[u] - reached:
                reached.add(w)
                todo.append(w)
        if reached != set(link):
            return v, sum(1 << w for w in reached)
    raise ValueError("closed leaf with connected links outside the witness table")


def leaf_hints(n, d, rows):
    """The hint of every closed leaf, keyed by its list in replay order."""
    leaves = []
    normalized_search(n, d, SearchNode(), leaves)
    index = {frozenset(map(tuple, w["faces"])): i for i, w in enumerate(rows)}
    hints = []
    for faces in leaves:
        key = "[" + ", ".join(f"({a}, {b}, {c})" for a, b, c in
                              list(reversed(faces[d:])) + faces[:d]) + "]"
        if len(faces) != 2 * n - 4:
            hint = ".short"
        elif frozenset(faces) in index:
            hint = f".witness {index[frozenset(faces)]}"
        else:
            hint = ".rejected {} {}".format(*link_failure(n, faces))
        hints.append(f"  ({key}, {hint})")
    return "def hints : List (List Tri × LeafHint) := [\n" + ",\n".join(hints) + "\n]\n\n"


def order_module(name, imports, body):
    header = "module\n\n" + "".join(f"public import {MODULE_ROOT}.{imp}\n" for imp in imports)
    header += ("\n@[expose] public section\n\nset_option maxRecDepth 1000000\n"
               "set_option maxHeartbeats 0\n\n"
               f"namespace {MODULE_ROOT}.{name}\n\nopen TriangulationSearch\n\n")
    return header + body + f"end {MODULE_ROOT}.{name}\n"


def main():
    data = json.loads(gzip.decompress(SOURCE.read_bytes()))
    DEST.mkdir(parents=True, exist_ok=True)
    targets = {row["id"]: i for i, row in enumerate(data["targets"])}
    header = "module\n\npublic import Ununfoldability.Vertex.Minima.TriangulationList\n\n@[expose] public section\n\nnamespace Ununfoldability.Vertex.Minima.TriangulationData\n\nopen TriangulationSearch\n\n"
    rows = []
    for row in data["targets"]:
        edges = "[" + ", ".join(f"({u}, {v})" for u, v in row["edges"]) + "]"
        faces = "[" + ", ".join(ls(t) for t in row["faces"]) + "]"
        rows.append(f'  ⟨"{row["id"]}", ⟨{row["V"]}, {faces}, {edges}⟩⟩')
    (DEST / "Targets.lean").write_text(header + "def targets : List CensusTarget := [\n" + ",\n".join(rows) + "\n]\n\nend Ununfoldability.Vertex.Minima.TriangulationData\n")
    groups = defaultdict(list)
    for w in data["witnesses"]:
        groups[w["n"], w["d"]].append(w)
    parts = []
    written = set()
    for (n, d), rows in sorted(groups.items()):
        name = f"Order{n}Degree{d}"
        parts.append((n, d, name))
        witnesses = []
        for w in rows:
            source = ", ".join("({}, {}, {})".format(*sorted(t)) for t in w["faces"])
            witnesses.append(f"  ⟨{n}, {d}, [{source}], {targets[w['target']]}, {ls(w['permutation'])}⟩")
        body = "def witnessesL : List LeafWitnessL := [\n" + ",\n".join(witnesses) + "\n]\n\n"
        body += "def witnesses : List LeafWitness := witnessesL.map LeafWitnessL.toWitness\n\n"
        body += leaf_hints(n, d, rows)
        root = SearchNode()
        normalized_search(n, d, root)
        state, fuel = f"fanL {d}", 2 * n - 4
        tactics, children = replay_shape(n, d, root, "search", state)
        imports = ["Targets"]
        if children:
            directory = DEST / name
            directory.mkdir(exist_ok=True)
            witness_module = f"{name}.Witnesses"
            (directory / "Witnesses.lean").write_text(order_module(name, imports, body))
            written.add(directory / "Witnesses.lean")
            imports, body = [witness_module], ""
            for child, child_name, triangle in children:
                branch = f"Branch{child_name.rsplit('_', 1)[1]}"
                imports.append(f"{name}.{branch}")
                branch_body = subtree_source(n, d, child, child_name, fuel - 1, f"({state})", triangle)
                (directory / f"{branch}.lean").write_text(order_module(name, [witness_module], branch_body))
                written.add(directory / f"{branch}.lean")
        body += replay_theorem(n, d, "search_checkedLF", fuel, state, tactics)
        body += (f"theorem search_checkedL :\n"
                 f"    checkL {n} {d} (fanL {d}) (acceptL targets witnessesL hints {n})\n"
                 f"      {fuel} ({state}) = true := by\n"
                 f"  rw [← checkLF_eq (by decide)]\n"
                 f"  exact search_checkedLF\n\n")
        body += root_theorem(n, d, fuel)
        (DEST / f"{name}.lean").write_text(order_module(name, imports, body))
    # Generated branch files that the current replay no longer uses are removed.
    for path in DEST.glob("*/*.lean"):
        if path not in written:
            assert re.fullmatch(r"(?:Branch\d+|Witnesses)\.lean", path.name), path
            path.unlink()
    for directory in DEST.iterdir():
        if directory.is_dir() and not any(directory.iterdir()):
            directory.rmdir()
    out = "module\n\n" + "".join(f"public import Ununfoldability.Vertex.Minima.TriangulationData.{name}\n" for _, _, name in parts)
    out += "\n@[expose] public section\n\n/-! Exhaustive normalized triangulations of orders four through nine. -/\n\nnamespace Ununfoldability.Vertex.Minima.TriangulationData\n\nopen TriangulationSearch\n\n"
    out += "def witnesses : List LeafWitness :=\n  " + concat([name + ".witnesses" for _, _, name in parts]) + "\n\n"
    out += "private def censusOrder (n d : Nat) : Prop :=\n    "
    out += " ∨\n    ".join(f"(n = {n} ∧ d = {d})" for n, d, _ in parts)
    out += "\n\nprivate instance (n d : Nat) : Decidable (censusOrder n d) := by\n  unfold censusOrder\n  infer_instance\n\n"
    out += "private theorem census_orders {n d : Nat} (hn : 4 ≤ n) (hn' : n ≤ 9)\n    (hd : d < n) (hmax : 6 * n - 12 ≤ n * d) : censusOrder n d := by\n"
    out += "  have h : ∀ n ∈ List.range 10, ∀ d ∈ List.range 9,\n      4 ≤ n → d < n → 6 * n - 12 ≤ n * d → censusOrder n d := by\n    decide +kernel\n"
    out += "  exact h n (List.mem_range.mpr (by omega)) d (List.mem_range.mpr (by omega)) hn hd hmax\n\n"
    out += "theorem normalized_census {n d : Nat} {T : TriangulationSearch.Complex}\n    (hn : 4 ≤ n) (hn' : n ≤ 9) (hd : d < n)\n    (hmax : 6 * n - 12 ≤ n * d)\n    (hseed : fan d ⊆ T) (hvalid : PartialValid n d (fan d) T)\n    (hclosed : ∀ e ∈ allEdges n, edgeCount T e = 0 ∨ edgeCount T e = 2)\n    (hdual : DualConnected n T) (hsize : T.card = 2 * n - 4)\n    (hlinks : CyclicLinks n T) :\n    ∃ w ∈ witnesses, w.vertices = n ∧ w.source = T ∧ ValidWitness targets w := by\n"
    out += "  rcases census_orders hn hn' hd hmax with " + " | ".join("h" for _ in parts) + "\n"
    for index, (_, d, name) in enumerate(parts):
        out += f"  · rcases h with ⟨rfl, rfl⟩\n    obtain ⟨w, hw, hn, hs, hv⟩ := checked_normalized_target\n      (by decide : 0 < {d}) hseed hvalid hclosed hdual hsize hlinks {name}.search_checked\n"
        out += "    refine ⟨w, ?_, hn, hs, hv⟩\n    unfold witnesses\n"
        out += "    apply List.mem_append_right _\n" * index
        if index < len(parts) - 1:
            out += "    exact List.mem_append_left _ hw\n"
        else:
            out += "    exact hw\n"
    out += "\nend Ununfoldability.Vertex.Minima.TriangulationData\n"
    (DEST.parent / "TriangulationData.lean").write_text(out)
    print(json.dumps({"parts": len(parts), "targets": len(targets), "witnesses": sum(map(len, groups.values()))}))


if __name__ == "__main__":
    main()
